import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.LanglandsSpectral.SL.CoreflectionConservative

/-!
# Restriction to the fibre over an initial object is unique

Two transformations into the same map, with Cartesian components and starting in the fibre over a
strongly initial vertex, have naturally equivalent starts: Cartesian lifts are unique.

## Main results

* `LanglandsSpectral.areNaturallyEquivalent_of_cartesian_coreflection`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {X S Z : SSet.{u}} [Quasicategory X] [Quasicategory S] {p : X ⟶ S} [InnerFibration p]
  {s₀ : S _⦋0⦌}

/-- **Restrictions along Cartesian transformations are unique**: two transformations with
Cartesian components into one map, from maps into the fibre over a strongly initial vertex, start
at naturally equivalent maps. -/
theorem areNaturallyEquivalent_of_cartesian_coreflection (hs₀ : IsStronglyInitial s₀)
    {h₁ h₂ : Z ⊗ Δ[1] ⟶ X} {F₁ F₂ : Z ⟶ (fibre p s₀ : SSet.{u})}
    (e₁ : ι₀ ≫ h₁ = F₁ ≫ (fibre p s₀).ι) (e₂ : ι₀ ≫ h₂ = F₂ ≫ (fibre p s₀).ι)
    (hm : ι₁ ≫ h₁ = ι₁ ≫ h₂)
    (c₁ : ∀ z, SSet.IsCartesianEdge p (homotopyTrace h₁ z))
    (c₂ : ∀ z, SSet.IsCartesianEdge p (homotopyTrace h₂ z)) :
    AreNaturallyEquivalent F₁ F₂ := by
  let S₀ : Z.Subcomplex := ⊥
  let A : (Z ⊗ Δ[1] : SSet.{u}).Subcomplex := cylinderRim S₀
  have hA := mem_cylinderRim_zero S₀
  let swap : ∀ Y : SSet.{u}, Δ[1] ⊗ Y ⟶ Y ⊗ Δ[1] := fun Y => lift (snd _ _) (fst _ _)
  obtain ⟨g, hg₀, hg₁, -⟩ := exists_homotopyOnEnds S₀ (Δ[1] ◁ (S₀.ι ▷ Δ[1]) ≫ snd _ _ ≫ h₁)
    (swap Z ≫ h₁) (swap Z ≫ h₂) (fun d _ b => b.2.elim) (fun d _ b => b.2.elim)
  have hcases : ∀ {d} (y : (A : SSet.{u}).obj d),
      ∃ (b : Z.obj d) (i : Fin 2),
          y = ⟨(b, endSimplex d i), end_mem_cylinderRim S₀ d b i⟩ := fun {d} y => by
    rcases (Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2 with h | h
    · obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
      exact ⟨y.1.1, i, Subtype.ext (Prod.ext rfl hi)⟩
    · exact h.elim
  have hF : ∀ (F : Z ⟶ (fibre p s₀ : SSet.{u})) d z,
      p.app d ((fibre p s₀).ι.app d (F.app d z)) = (const s₀ : Z ⟶ S).app d z := fun F d z =>
    congrArg (fun φ : Z ⟶ S => φ.app d z)
      ((congrArg (F ≫ ·) (fibre_ι_comp p s₀)).trans (comp_const _ _))
  -- the comparison in the base
  let pt : S ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from S
  have hinit : IsInitialOver pt s₀ := fun m τ _ _ hτ =>
    (hs₀ m τ hτ).imp fun _ h => ⟨h, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨P, hP, hP₀, hP₁, -⟩ := IsInitialOver.exists_cylinder_lift (π := pt) A
    (lift (snd _ _) (fst _ _) ≫ g ≫ p) (g₀ := SSet.const s₀)
    (g₁ := fst Z Δ[1] ≫ (ι₁ ≫ h₁) ≫ p)
    (by
      ext d y
      obtain ⟨z, i, rfl⟩ := hcases y
      fin_cases i
      · refine (congrArg (p.app d) (hg₀ d _ z)).trans ?_
        exact (congrArg (p.app d)
          (congrArg (fun φ : Z ⟶ X => φ.app d z) e₁)).trans (hF F₁ d z)
      · refine (congrArg (p.app d) (hg₁ d _ z)).trans ?_
        exact (congrArg (p.app d)
          (congrArg (fun φ : Z ⟶ X => φ.app d z) e₂)).trans (hF F₂ d z))
    (by
      ext d y
      obtain ⟨z, i, rfl⟩ := hcases y
      fin_cases i
      · exact congrArg (p.app d) (hg₀ d _ z)
      · exact (congrArg (p.app d) (hg₁ d _ z)).trans
          (congrArg (p.app d) (congrArg (fun φ : Z ⟶ X => φ.app d z) hm).symm))
    (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun m b _ => by rwa [SSet.const_app_vertex]
  -- lifted
  obtain ⟨l, hl, hl₁, hlP⟩ := exists_lift_homotopy_one_of_isCartesianEdge (p := p) A hA g
    (fst Z Δ[1] ≫ ι₁ ≫ h₁) (swap _ ≫ P)
    (by
      ext d y
      obtain ⟨z, i, rfl⟩ := hcases y
      fin_cases i
      · exact hg₀ d _ z
      · exact (hg₁ d _ z).trans (congrArg (fun φ : Z ⟶ X => φ.app d z) hm).symm)
    (by
      ext d ⟨r, y⟩
      exact (congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ S => φ.app d (y, r)) hP).symm)
    (by
      ext d ⟨z, t⟩
      exact (congrArg (fun φ : Z ⊗ Δ[1] ⟶ S => φ.app d (z, t)) hP₁).symm)
    (fun m b _ _ => by
      obtain ⟨z, i, hzi⟩ := hcases (⟨(Z ⊗ Δ[1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b, hA _⟩ : (A : SSet.{u}) _⦋0⦌)
      rw [hzi]
      fin_cases i
      · refine (congrArg (SSet.IsCartesianEdge p) (congrArg SSet.yonedaEquiv ?_)).mp (c₁ z)
        ext d t
        refine ((hg₀ d t ((const z : (Δ[1] : SSet.{u}) ⟶ Z).app d t)).symm.trans
          (congrArg (fun w => g.app d (t, w)) ?_) :)
        exact Subtype.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl))
      · refine (congrArg (SSet.IsCartesianEdge p) (congrArg SSet.yonedaEquiv ?_)).mp (c₂ z)
        ext d t
        refine ((hg₁ d t ((const z : (Δ[1] : SSet.{u}) ⟶ Z).app d t)).symm.trans
          (congrArg (fun w => g.app d (t, w)) ?_) :)
        exact Subtype.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)))
  have hl' : ∀ d r z (i : Fin 2), l.app d (r, (z, endSimplex d i)) =
      g.app d (r, ⟨(z, endSimplex d i), end_mem_cylinderRim S₀ d z i⟩) := fun d r z i =>
    congrArg (fun φ : Δ[1] ⊗ (A : SSet.{u}) ⟶ X =>
      φ.app d (r, ⟨(z, endSimplex d i), end_mem_cylinderRim S₀ d z i⟩)) hl
  let Γ : (Z ⊗ Δ[1]) ⊗ Δ[1] ⟶ X := lift (snd _ _) (fst _ _) ≫ l
  have hΓp : ∀ d y, p.app d ((ι₀ ≫ Γ).app d y) = (const s₀ : Z ⊗ Δ[1] ⟶ S).app d y := fun d y =>
    (congrArg (fun φ : Δ[1] ⊗ (Z ⊗ Δ[1]) ⟶ S => φ.app d (endSimplex d 0, y)) hlP).trans
      (congrArg (fun φ : Z ⊗ Δ[1] ⟶ S => φ.app d y) hP₀)
  let M : Z ⊗ Δ[1] ⟶ (fibre p s₀ : SSet.{u}) := Subcomplex.lift (ι₀ ≫ Γ)
    (range_le_fibre _ _ _ (by ext d y; exact hΓp d y))
  refine ⟨M, (cancel_mono (fibre p s₀).ι).1 ?_, (cancel_mono (fibre p s₀).ι).1 ?_, fun z => ?_⟩
  · rw [Category.assoc, Subcomplex.lift_ι, ← e₁]
    ext d z
    exact (hl' d _ z 0).trans (hg₀ d _ z)
  · rw [Category.assoc, Subcomplex.lift_ι, ← e₂]
    ext d z
    exact (hl' d _ z 1).trans (hg₁ d _ z)
  -- the component at `z`
  let t₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let t₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let q : Edge t₀ t₁ :=
    Edge.mk (SSet.yonedaEquiv (𝟙 _)) (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl)
  let ez : Edge ((z, t₀) : (Z ⊗ Δ[1] : SSet.{u}) _⦋0⦌) (z, t₁) :=
    Edge.mk (X := (Z ⊗ Δ[1] : SSet.{u}))
      (((const z : (Δ[1] : SSet.{u}) ⟶ Z).app _ q.edge, q.edge) : (Z ⊗ Δ[1] : SSet.{u}) _⦋1⦌)
      (Prod.ext (show Z.δ 1 ((const z : (Δ[1] : SSet.{u}) ⟶ Z).app _ q.edge) = z from
          (δ_naturality_apply (const z : (Δ[1] : SSet.{u}) ⟶ Z) 1 q.edge).symm.trans
            (SSet.const_app_vertex _ _))
        (show (Δ[1] : SSet.{u}).δ 1 q.edge = t₀ from q.src_eq))
      (Prod.ext (show Z.δ 0 ((const z : (Δ[1] : SSet.{u}) ⟶ Z).app _ q.edge) = z from
          (δ_naturality_apply (const z : (Δ[1] : SSet.{u}) ⟶ Z) 0 q.edge).symm.trans
            (SSet.const_app_vertex _ _))
        (show (Δ[1] : SSet.{u}).δ 0 q.edge = t₁ from q.tgt_eq))
  have hsq := homMk_component_square Γ (F := ι₀ ≫ Γ) (G := fst Z Δ[1] ≫ ι₁ ≫ h₁) rfl (by
    ext d ⟨y, t⟩
    exact congrArg (fun φ : Z ⊗ Δ[1] ⟶ X => φ.app d (y, t)) hl₁) ez
  have htop : SSet.IsCartesianEdge p (ez.map (fst Z Δ[1] ≫ ι₁ ≫ h₁)).edge := by
    refine isCartesianEdge_of_isInvertibleEdge inferInstance _ ((isInvertibleEdge_iff_edge _).2
      ⟨(Edge.InvStruct.invStructId ((ι₁ ≫ h₁).app _ z)).ofEq ?_⟩)
    rw [Edge.id_edge]
    refine Eq.trans ?_ (congrArg ((ι₁ ≫ h₁).app (op ⦋1⦌))
      (const_app_one (A := (Δ[1] : SSet.{u})) z q.edge)).symm
    exact (NatTrans.naturality_apply (ι₁ ≫ h₁) _ _).symm
  obtain ⟨w, hw⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (MapEdge.component Γ rfl (by
      ext d ⟨y, t⟩
      exact congrArg (fun φ : Z ⊗ Δ[1] ⟶ X => φ.app d (y, t)) hl₁) (z, t₀)).toTruncated ≫
      HomotopyCategory.homMk (ez.map (fst Z Δ[1] ≫ ι₁ ≫ h₁)).toTruncated)
  have hside : ∀ i : Fin 2,
      SSet.IsCartesianEdge p (SSet.yonedaEquiv (lift (const
        ((z, stdSimplex.obj₀Equiv.symm i) : (Z ⊗ Δ[1] : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1]) ≫ Γ)) := by
    intro i
    fin_cases i
    · refine (congrArg (SSet.IsCartesianEdge p) (congrArg SSet.yonedaEquiv ?_)).mp (c₁ z)
      ext d t
      refine Eq.trans ?_ ((congrArg (fun s => l.app d
        (t, ((const z : (Δ[1] : SSet.{u}) ⟶ Z).app d t, s)))
        (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
          ((hl' d t _ 0).trans (hg₀ d t _))).symm
      rfl
    · refine (congrArg (SSet.IsCartesianEdge p) (congrArg SSet.yonedaEquiv ?_)).mp (c₂ z)
      ext d t
      refine Eq.trans ?_ ((congrArg (fun s => l.app d
        (t, ((const z : (Δ[1] : SSet.{u}) ⟶ Z).app d t, s)))
        (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
          ((hl' d t _ 1).trans (hg₁ d t _))).symm
      rfl
  have hwC : SSet.IsCartesianEdge p w.edge :=
    isCartesianEdge_of_homMk_comp hw.symm (hside 0) htop
  obtain ⟨cs⟩ := (TwoCells.nonempty_compStruct_iff _ _ w).2 (hsq.symm.trans hw.symm)
  have hM : SSet.IsCartesianEdge p (ez.map (ι₀ ≫ Γ)).edge := by
    have h := IsCartesianEdge.first_of_triangle inferInstance cs.simplex
      (cs.d₀.symm ▸ hside 1) (cs.d₁.symm ▸ hwC)
    rwa [cs.d₂] at h
  have hinv := IsCartesianEdge.isInvertibleEdge_of_degenerate inferInstance _ hM (s := s₀)
    ((hΓp _ ez.edge).trans (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => S.map φ.op s₀)
      (SimplexCategory.eq_const_to_zero (SimplexCategory.σ 0)).symm))
  have hcc : IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (const z) (𝟙 Δ[1]) ≫ M) : (fibre p s₀ : SSet.{u}) _⦋1⦌).1 :=
    isCoCartesianEdge_of_isInvertibleEdge inferInstance _ ((isInvertibleEdge_iff_edge _).1 hinv)
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre (Edge.mk' _) hcc
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end LanglandsSpectral

end
