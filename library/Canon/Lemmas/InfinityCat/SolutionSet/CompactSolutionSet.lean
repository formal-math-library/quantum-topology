import Canon.InfinityCat.AccessibleFunctor
import Canon.Lemmas.InfinityCat.CompactObjects.Components
import Canon.Lemmas.InfinityCat.Generation.CompactFactor
import Canon.Lemmas.InfinityCat.SolutionSet.FilteredRetract
import Canon.Lemmas.InfinityCat.SolutionSet.UnderObjectsEdge
import Mathlib.SetTheory.Cardinal.UnivLE

/-!
# Solution sets at compact objects

Let `G : D ⟶ C` be an accessible functor out of a presentable infinity-category, `C` with small
fillers, and `s` a compact object of `C`.  Every arrow `s ⟶ G d` factors, up to homotopy, through
an arrow to the image of an object of a small set: `d` is a retract of a filtered colimit of such
objects, which `G` preserves.  So `s / G` has a small weakly initial set (Lurie, *Higher topos
theory*, proof of Corollary 5.5.2.9).

## Main results

* `InfinityCat.exists_solutionSet_of_isCardinalCompact`: the small set.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open SSet.Truncated (HomotopyCategory)

variable {C D : SSet.{u}}

/-- An edge of a quasicategory followed by another gives an edge. -/
theorem nonempty_edge_trans [Quasicategory C] {x y z : C _⦋0⦌} (a : Edge x y) (b : Edge y z) :
    Nonempty (Edge x z) :=
  ⟨(TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated)).choose⟩

/-- A small set of edges out of `c` into values of `G` at a small set of objects meets every
such edge up to an edge of `c / G`. -/
theorem exists_small_underObjects_representatives [Quasicategory C] (hC : HasSmallFillers.{w} C)
    (G : D ⟶ C) (c : C _⦋0⦌) (T : Set (D _⦋0⦌)) [Small.{w} T] :
    ∃ S : Set ((underObjects G c) _⦋0⦌), Small.{w} S ∧
      ∀ t ∈ T, ∀ g : Edge c (G.app _ t), ∃ y ∈ S, Nonempty (Edge y (underObjects.ofEdge g)) := by
  have : Small.{w} ({c} : Set (C _⦋0⦌)) := Countable.toSmall _
  have : Small.{w} (G.app (op ⦋0⦌) '' T) := small_image _ _
  obtain ⟨J, hJ, hJv, hmodel⟩ :=
    hC.exists_smallModel_of_vertices (({c} : Set (C _⦋0⦌)) ∪ G.app (op ⦋0⦌) '' T)
  let Rep := Σ t : T, {e : Edge c (G.app _ t.1) // e.edge ∈ J.obj (op ⦋1⦌)}
  have : Small.{w} Rep := by
    have := hJ (op ⦋1⦌)
    refine small_of_injective (β := T × J.obj (op ⦋1⦌)) (f := fun p => (p.1, ⟨_, p.2.2⟩))
      fun p q h => ?_
    obtain ⟨t, e, he⟩ := p
    obtain ⟨t', e', he'⟩ := q
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain rfl : e = e' := Edge.ext h
    rfl
  refine ⟨Set.range fun p : Rep => underObjects.ofEdge p.2.1, small_range _, fun t ht g => ?_⟩
  let A : (Δ[1] : SSet.{u}).Subcomplex := constantSimplices Δ[1]
  let γ : Δ[1] ⟶ C := SSet.yonedaEquiv.symm g.edge
  have hγ : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌, γ.app _ v ∈ J.obj (op ⦋0⦌) := fun v => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    refine (hJv _).2 ?_
    obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    · refine Or.inl ?_
      refine Eq.trans ?_ g.src_eq
      exact (δ_yonedaEquiv_eq_app γ 1).symm.trans (congrArg (C.δ 1) (Equiv.apply_symm_apply _ _))
    · refine Or.inr ⟨t, ht, Eq.symm ?_⟩
      refine Eq.trans ?_ g.tgt_eq
      exact (δ_yonedaEquiv_eq_app γ 0).symm.trans (congrArg (C.δ 0) (Equiv.apply_symm_apply _ _))
  obtain ⟨r, hr, hγr⟩ := hmodel _ A mem_constantSimplices γ (range_constantSimplices_le _ _ hγ)
  have hrA : ∀ v, r.app _ v = γ.app _ v := fun v =>
    congrArg (fun ψ : (A : SSet.{u}) ⟶ C => ψ.app _ ⟨v, mem_constantSimplices v⟩) hγr.comp_eq
  let e : Edge c (G.app _ t) := Edge.mk (SSet.yonedaEquiv r)
    ((δ_yonedaEquiv_eq_app r 1).trans ((hrA _).trans ((δ_yonedaEquiv_eq_app γ 1).symm.trans
      ((congrArg (C.δ 1) (Equiv.apply_symm_apply _ _)).trans g.src_eq))))
    ((δ_yonedaEquiv_eq_app r 0).trans ((hrA _).trans ((δ_yonedaEquiv_eq_app γ 0).symm.trans
      ((congrArg (C.δ 0) (Equiv.apply_symm_apply _ _)).trans g.tgt_eq))))
  refine ⟨_, ⟨⟨⟨t, ht⟩, e, hr _ ⟨_, rfl⟩⟩, rfl⟩, ?_⟩
  obtain ⟨H, H₀, H₁, HA⟩ := hγr.symm mem_constantSimplices
  let f : Δ[1] ⟶ underObjects G c := underObjects.mk (SSet.const t) ((β_ _ _).hom ≫ H)
    (by
      ext m z
      refine (congrArg (fun ψ : (A : SSet.{u}) ⊗ Δ[1] ⟶ C => ψ.app m
        (⟨_, ⟨stdSimplex.obj₀Equiv.symm 0, rfl⟩⟩, z)) HA).trans ?_
      change r.app m ((Δ[1] : SSet.{u}).map _ _) = _
      rw [NatTrans.naturality_apply, hrA]
      exact congrArg (C.map _) ((δ_yonedaEquiv_eq_app γ 1).symm.trans
        ((congrArg (C.δ 1) (Equiv.apply_symm_apply _ _)).trans g.src_eq)))
    (by
      ext m z
      refine (congrArg (fun ψ : (A : SSet.{u}) ⊗ Δ[1] ⟶ C => ψ.app m
        (⟨_, ⟨stdSimplex.obj₀Equiv.symm 1, rfl⟩⟩, z)) HA).trans ?_
      change r.app m ((Δ[1] : SSet.{u}).map _ _) = _
      rw [NatTrans.naturality_apply, hrA, const_comp]
      exact congrArg (C.map _) ((δ_yonedaEquiv_eq_app γ 0).symm.trans
        ((congrArg (C.δ 0) (Equiv.apply_symm_apply _ _)).trans g.tgt_eq)))
  have hf : ∀ i : Fin 2, (underObjects G c).δ i (SSet.yonedaEquiv f) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (n := 0) i ≫ f) := fun i => by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine ⟨Edge.mk (SSet.yonedaEquiv f) ?_ ?_⟩
  · dsimp only
    rw [hf, underObjects.ofEdge]
    refine congrArg SSet.yonedaEquiv (underObjects.hom_ext ?_ ?_)
    · rw [Category.assoc, underObjects.mk_base, underObjects.mk_base, comp_const]
    · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, underObjects.homotopy_mk]
      ext ⟨⟨q⟩⟩ ⟨z, s⟩
      exact (congrArg (fun y => H.app (op ⦋q⦌) (s, y))
        (show (SSet.stdSimplex.δ (n := 0) 1).app (op ⦋q⦌) z = endSimplex (op ⦋q⦌) 0 from SSet.stdSimplex.ext _ _
          fun l => (by decide : ∀ a : Fin 1, (1 : Fin 2).succAbove a = 0) (z l))).trans
        ((congrArg (fun ψ : Δ[1] ⟶ C => ψ.app (op ⦋q⦌) s) H₀).trans
          (congrArg (fun ψ : Δ[1] ⟶ C => ψ.app (op ⦋q⦌) s)
            (Equiv.symm_apply_apply SSet.yonedaEquiv r).symm))
  · dsimp only
    rw [hf, underObjects.ofEdge]
    refine congrArg SSet.yonedaEquiv (underObjects.hom_ext ?_ ?_)
    · rw [Category.assoc, underObjects.mk_base, underObjects.mk_base, comp_const]
    · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, underObjects.homotopy_mk]
      ext ⟨⟨q⟩⟩ ⟨z, s⟩
      exact (congrArg (fun y => H.app (op ⦋q⦌) (s, y))
        (show (SSet.stdSimplex.δ (n := 0) 0).app (op ⦋q⦌) z = endSimplex (op ⦋q⦌) 1 from SSet.stdSimplex.ext _ _
          fun l => (by decide : ∀ a : Fin 1, (0 : Fin 2).succAbove a = 1) (z l))).trans
        (congrArg (fun ψ : Δ[1] ⟶ C => ψ.app (op ⦋q⦌) s) H₁)

/-- An arrow to the image of a retract of `v` that factors through the image of an edge `t ⟶ v`
receives an edge of `c / G` from an arrow to the image of `t`. -/
theorem nonempty_edge_of_retract [Quasicategory C] [Quasicategory D] {G : D ⟶ C} {c : C _⦋0⦌}
    {t v d : D _⦋0⦌} (g : Edge c (G.app _ t)) (e : Edge c (G.app _ d)) (ℓ : Edge t v)
    (f : Edge v d) (i : Edge d v)
    (hif : HomotopyCategory.homMk i.toTruncated ≫ HomotopyCategory.homMk f.toTruncated = 𝟙 _)
    (h : HomotopyCategory.homMk g.toTruncated ≫ HomotopyCategory.homMk (ℓ.map G).toTruncated =
      HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk (i.map G).toTruncated) :
    Nonempty (Edge (underObjects.ofEdge g) (underObjects.ofEdge e)) := by
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk ℓ.toTruncated ≫ HomotopyCategory.homMk f.toTruncated)
  obtain ⟨sa⟩ := (TwoCells.nonempty_compStruct_iff ℓ f a).2 ha.symm
  obtain ⟨si⟩ := (TwoCells.nonempty_compStruct_iff i f (Edge.id d)).2
    (hif.trans (HomotopyCategory.homMk_id _).symm)
  refine underObjects.nonempty_edge_ofEdge g e a ?_
  rw [← (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨sa.map G⟩]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans ?_
  rw [Category.assoc, (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨si.map G⟩, Edge.map_id]
  exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)

/-- For a compact object `s` and an accessible functor `G` out of a presentable quasicategory,
`s / G` has a small weakly initial set. -/
theorem exists_solutionSet_of_isCardinalCompact [Quasicategory C] [Quasicategory D]
    (hC : HasSmallFillers.{w} C) (hD : IsPresentable.{w} D) (G : D ⟶ C)
    (hG : IsAccessibleFunctor.{w} G) {κ : Cardinal.{w}} (hκ : κ.IsRegular) {s : C _⦋0⦌}
    (hs : IsCardinalCompact.{w} κ s) :
    ∃ S : Set ((underObjects G s) _⦋0⦌), Small.{w} S ∧
      ∀ x, ∃ y ∈ S, Nonempty (Edge y x) := by
  obtain h | h := univLE_total.{w, u}
  swap
  · exact ⟨Set.univ, inferInstance, fun x => ⟨x, trivial, ⟨Edge.id x⟩⟩⟩
  have := underObjects.quasicategory G s
  obtain ⟨κ₀, hκ₀, hG⟩ := hG
  have hτ : (max κ κ₀).IsRegular := by
    rcases max_cases κ κ₀ with ⟨e, -⟩ | ⟨e, -⟩ <;> rwa [e]
  obtain ⟨T, hT, hTd⟩ := exists_filtered_retract hD hτ
  obtain ⟨S, hS, hST⟩ := exists_small_underObjects_representatives hC G s T
  refine ⟨S, hS, fun x => ?_⟩
  obtain ⟨d, e, rfl⟩ := underObjects.exists_ofEdge_eq x
  obtain ⟨J, P, u, f, i, hJs, hJ, hP, hPT, hif⟩ := hTd d
  have hmono : ∀ κ' ≤ max κ κ₀, IsCardinalFiltered.{w} κ' J := fun κ' h' =>
    ⟨hJ.1, fun A p hA => hJ.2 A p (hA.trans_le (Cardinal.lift_le.2 h'))⟩
  obtain ⟨c, hc, hca⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ P) P u rfl hP.choose
  have hGP : IsColimitCocone (P ≫ G) (G.app _ u) := by
    rw [← hc, ← hca]
    exact (mapsToColimit_iff_isColimitCocone G c).1
      (hG J hJs _ c (hmono κ₀ (le_max_right _ _))
        (IsColimitCocone.sset (by rw [hc, hca]; exact hP)))
  obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk (i.map G).toTruncated)
  obtain ⟨k, g, ℓ, hℓ, hgℓ⟩ := hGP.exists_factor_of_isCardinalCompact hs hJs
    (hmono κ (le_max_left _ _)) (hJ.nonempty_vertex hτ.aleph0_le) e'
  let ℓ₀ : Edge ((ι₀ ≫ P).app _ k) u := MapEdge.component P rfl hP.choose k |>.ofEq rfl
    (SSet.const_app_vertex _ _)
  have hk : (ι₀ ≫ P ≫ G).app _ k = G.app _ ((ι₀ ≫ P).app _ k) := by
    rw [← Category.assoc]
    rfl
  have hℓ₀ : (ℓ₀.map G).edge = ℓ.edge := by
    rw [hℓ, ← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  let g' : Edge s (G.app _ ((ι₀ ≫ P).app _ k)) := g.ofEq rfl hk
  obtain ⟨ε'⟩ : Nonempty (Edge (underObjects.ofEdge g') (underObjects.ofEdge e)) := by
    refine nonempty_edge_of_retract g' e ℓ₀ f i hif ?_
    have key : ∀ (y y' : C _⦋0⦌) (g : Edge s y) (ℓ : Edge y (G.app _ u)) (g' : Edge s y')
        (ℓ' : Edge y' (G.app _ u)), y = y' → g'.edge = g.edge → ℓ'.edge = ℓ.edge →
        HomotopyCategory.homMk g'.toTruncated ≫ HomotopyCategory.homMk ℓ'.toTruncated =
          HomotopyCategory.homMk g.toTruncated ≫ HomotopyCategory.homMk ℓ.toTruncated := by
      rintro y _ g ℓ g' ℓ' rfl h₁ h₂
      rw [Edge.ext h₁, Edge.ext h₂]
    exact ((key _ _ g ℓ g' (ℓ₀.map G) hk rfl hℓ₀).trans hgℓ).trans he'
  obtain ⟨y, hy, ⟨ε⟩⟩ := hST _ (hPT k) g'
  exact ⟨y, hy, nonempty_edge_trans ε ε'⟩

end InfinityCat
