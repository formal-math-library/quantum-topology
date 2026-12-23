import Canon.InfinityCat.Equivalence
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.FamiliesFromInitial
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Coherent sections with an initial value

Let `p : X ⟶ N(D)` be a coCartesian fibration and `K` isomorphic to the nerve of a category with
an initial object `j₀`.  Among the maps `K ⟶ X` over a given one, those that send every edge to a
coCartesian edge and `j₀` to an initial object of its fibre form a contractible simplicial set
(Lurie, *Higher topos theory*, Proposition 4.3.2.15).

## Main results

* `InfinityCat.trivialFibrations_toUnit_initialSections`.
* `InfinityCat.isEquivalence_of_contractible`: a map between contractible simplicial sets is an
  equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A map between simplicial sets that are trivially fibred over the point is an equivalence. -/
theorem isEquivalence_of_contractible {A B : SSet.{u}} [Quasicategory A] [Quasicategory B]
    (hA : trivialFibrations (stdSimplex.isTerminalObj₀.from A))
    (hB : trivialFibrations (stdSimplex.isTerminalObj₀.from B)) (a : A _⦋0⦌) (R : A ⟶ B) :
    IsEquivalence R :=
  ⟨inferInstance, inferInstance, SSet.const a,
    areNaturallyEquivalent_of_comp_eq hA (stdSimplex.isTerminalObj₀.hom_ext _ _),
    areNaturallyEquivalent_of_comp_eq hB (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

/-- Maps to `Z` over a given map out of a nerve with an initial object that send all edges to
coCartesian edges and the initial object to an initial object of its fibre form a contractible
simplicial set. -/
theorem trivialFibrations_toUnit_initialSections {J D : Type u} [Category.{0} J] [Category.{0} D]
    {K Z : SSet.{u}} (i : K ≅ nerve J) {j₀ : J} (h₀ : IsInitial j₀) (k₀ : K _⦋0⦌)
    (hk₀ : i.inv.app (op ⦋0⦌) (nerveEquiv.symm j₀) = k₀) {p : Z ⟶ nerve D} [Quasicategory Z]
    (hp : IsCoCartesianFibration p) (g : K ⟶ nerve D) (s₀ : (nerve D) _⦋0⦌)
    (hs₀ : g.app _ k₀ = s₀) (S : ((ihom K).obj Z).Subcomplex)
    (hover : S.ι ≫ (ihom K).map p = SSet.const (homVertexEquiv K (nerve D) g))
    (hfull : ∀ (n : ℕ) (z : Δ[n] ⟶ (ihom K).obj Z),
      z ≫ (ihom K).map p = SSet.const (homVertexEquiv K (nerve D) g) →
      (∀ k, z.app _ k ∈ S.obj (op ⦋0⦌)) → Subcomplex.range z ≤ S)
    (hmem : ∀ F : K ⟶ Z, F ≫ p = g →
      (homVertexEquiv K Z F ∈ S.obj (op ⦋0⦌) ↔
        (∀ e : K _⦋1⦌, IsCoCartesianEdge p (F.app _ e)) ∧
          ∃ h : F.app _ k₀ ∈ (fibre p s₀).obj (op ⦋0⦌),
            IsHomInitial (fibre p s₀ : SSet.{u}) ⟨_, h⟩))
    (hne : ∃ y : (fibre p s₀ : SSet.{u}) _⦋0⦌, IsHomInitial (fibre p s₀ : SSet.{u}) y) :
    trivialFibrations (stdSimplex.isTerminalObj₀.from (S : SSet.{u})) := by
  have : InnerFibration p := hp.1
  have : Quasicategory (fibre p s₀ : SSet.{u}) := quasicategory_fibre p _
  have hvert : ∀ (v : (S : SSet.{u}) _⦋0⦌),
      ((homVertexEquiv K Z).symm v.1) ≫ p = g := fun v => by
    rw [← homVertexEquiv_symm_map_app]
    refine (homVertexEquiv K (nerve D)).symm_apply_eq.2 ?_
    exact ((congrArg (fun φ : (S : SSet.{u}) ⟶ _ => φ.app (op ⦋0⦌) v) hover).trans
      (SSet.const_app_vertex _ _))
  rw [trivialFibrations, rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  let G : K ⊗ (∂Δ[n] : SSet.{u}) ⟶ Z := MonoidalClosed.uncurry (σ ≫ S.ι)
  have hG : G ≫ p = fst _ _ ≫ g := by
    rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, hover, comp_const]
    refine MonoidalClosed.curry_injective ?_
    rw [MonoidalClosed.curry_uncurry]
    ext m t
    apply Functor.functorHom_ext
    intro Y f
    rfl
  have hGv : ∀ l : (∂Δ[n] : SSet.{u}) _⦋0⦌,
      (homVertexEquiv K Z).symm ((σ ≫ S.ι).app _ l) = lift (𝟙 K) (SSet.const l) ≫ G :=
    fun l => homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _
  have hGmem : ∀ l : (∂Δ[n] : SSet.{u}) _⦋0⦌,
      (∀ e : K _⦋1⦌, IsCoCartesianEdge p ((lift (𝟙 K) (SSet.const l) ≫ G).app _ e)) ∧
        ∃ h : (lift (𝟙 K) (SSet.const l) ≫ G).app _ k₀ ∈ (fibre p s₀).obj (op ⦋0⦌),
          IsHomInitial (fibre p s₀ : SSet.{u}) ⟨_, h⟩ := fun l => by
    rw [← hGv l]
    exact (hmem _ (hvert (σ.app _ l))).1 (by rw [Equiv.apply_symm_apply]; exact (σ.app _ l).2)
  -- the boundary of values at the initial object, filled in the fibre
  let a : (∂Δ[n] : SSet.{u}) ⟶ fibre p s₀ :=
    Subcomplex.lift (lift (SSet.const k₀) (𝟙 _) ≫ G) (range_le_fibre _ _ _ (by
      rw [Category.assoc, hG, lift_fst_assoc, SSet.const_comp, hs₀]))
  obtain ⟨x, hx, hxi⟩ : ∃ x : Δ[n] ⟶ (fibre p s₀ : SSet.{u}), ∂Δ[n].ι ≫ x = a ∧
      ∀ k, IsHomInitial (fibre p s₀ : SSet.{u}) (x.app _ k) := by
    obtain _ | m := n
    · obtain ⟨y, hy⟩ := hne
      exact ⟨SSet.const y, by ext,
        fun k => by rwa [SSet.const_app_vertex]⟩
    · have ha : ∀ l, IsHomInitial (fibre p s₀ : SSet.{u}) (a.app _ l) := fun l => by
        obtain ⟨-, h, hi⟩ := hGmem l
        refine (congrArg (IsHomInitial _) (Subtype.ext ?_)).mpr hi
        exact lift_const_id_comp_app_eq G k₀ l
      obtain ⟨τ', hτ'⟩ := isStronglyInitial_of_isHomInitial (ha (boundaryVertex m 0)) m a rfl
      refine ⟨τ', hτ', fun k => ?_⟩
      have := ha ⟨k, by simp [boundary_obj_eq_univ]⟩
      rwa [← hτ'] at this
  let G' : nerve J ⊗ (∂Δ[n] : SSet.{u}) ⟶ Z := i.inv ▷ _ ≫ G
  obtain ⟨w, hwp, hwG, hwx, hwe⟩ := exists_family_of_isInitial (p := p) h₀ (i.inv ≫ g) (∂Δ[n])
    (x ≫ (fibre p s₀).ι)
    (by rw [Category.assoc, fibre_ι_comp, comp_const]
        exact congrArg SSet.const ((congrArg (g.app _) hk₀).trans hs₀).symm)
    G' (by rw [Category.assoc, hG, whiskerRight_fst_assoc])
    (by
      rw [reassoc_of% hx, Subcomplex.lift_ι, ← Category.assoc]
      congr 1
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst]
        exact (SSet.const_comp _ _).trans (congrArg SSet.const hk₀)
      · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd])
    (fun j l => by
      have := (hGmem l).1 (i.inv.app _ (nerve.edgeMk (h₀.to j)).edge)
      refine (congrArg (IsCoCartesianEdge p) ?_).mp this
      exact congrArg (G.app (op ⦋1⦌)) (Prod.ext rfl (SSet.const_app_one_eq_σ l _)))
    (fun y j hy => hp.2 y _ ((δ_naturality_apply _ 1 _).symm.trans
      ((congrArg ((i.inv ≫ g).app _) (nerve.edgeMk (h₀.to j)).src_eq).trans hy.symm)))
  let W : K ⊗ Δ[n] ⟶ Z := i.hom ▷ _ ≫ w
  have hW : W ≫ p = fst _ _ ≫ g := by
    rw [Category.assoc, hwp, whiskerRight_fst_assoc, Iso.hom_inv_id_assoc]
  let z : Δ[n] ⟶ (ihom K).obj Z := MonoidalClosed.curry W
  have hz : z ≫ (ihom K).map p = SSet.const (homVertexEquiv K (nerve D) g) := by
    rw [← MonoidalClosed.curry_natural_right, hW]
    ext m t
    apply Functor.functorHom_ext
    intro Y f
    rfl
  have hzS : Subcomplex.range z ≤ S := hfull n z hz fun k => by
    have hk : (homVertexEquiv K Z).symm (z.app _ k) = lift (𝟙 K) (SSet.const k) ≫ W := by
      rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
    rw [← Equiv.apply_symm_apply (homVertexEquiv K Z) (z.app _ k), hk]
    have hval : (lift (𝟙 K) (SSet.const k) ≫ W).app _ k₀ = (x.app _ k).1 := by
      refine (lift_const_id_comp_app_eq W k₀ k).symm.trans ?_
      refine (congrArg (fun φ : (Δ[n] : SSet.{u}) ⟶ Z => φ.app _ k) ?_).trans
        (congrArg (fun φ : (Δ[n] : SSet.{u}) ⟶ Z => φ.app _ k) hwx |>.trans rfl)
      rw [← Category.assoc]
      congr 1
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst]
        exact (SSet.const_comp _ _).trans (congrArg SSet.const
          ((congrArg (i.hom.app _) hk₀.symm).trans (i.inv_hom_id_app_apply (op ⦋0⦌) _)))
      · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
    refine (hmem _ (by rw [Category.assoc, hW, lift_fst_assoc, Category.id_comp])).2
      ⟨fun e => ?_, hval ▸ (x.app _ k).2, ?_⟩
    · refine (congrArg (IsCoCartesianEdge p) ?_).mp (hwe (i.hom.app _ e) k)
      exact congrArg (w.app (op ⦋1⦌)) (Prod.ext rfl (SSet.const_app_one_eq_σ k e).symm)
    · exact (congrArg (IsHomInitial _) (Subtype.ext hval)).mpr (hxi k)
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift z hzS, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine (cancel_mono S.ι).1 ?_
  rw [Category.assoc, Subcomplex.lift_ι, ← MonoidalClosed.curry_natural_left]
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_curry]
  change K ◁ ∂Δ[n].ι ≫ i.hom ▷ _ ≫ w = G
  rw [← Category.assoc, whisker_exchange, Category.assoc, hwG, ← Category.assoc,
    ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

end InfinityCat
