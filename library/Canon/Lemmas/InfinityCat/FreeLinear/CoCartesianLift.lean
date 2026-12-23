import Canon.Lemmas.InfinityCat.FreeLinear.VertexSkeleton
import Canon.Lemmas.InfinityCat.PrismLifting

/-!
# CoCartesian lifts of homotopies

For an inner fibration `p : X ⟶ S`, a homotopy in `S` lifts to `X` from a given start with
coCartesian components as soon as each of its components has a coCartesian lift from that start,
relative to any simplicial subset on which such a lift is given.  This is the form of Lurie,
*Higher topos theory*, Proposition 3.1.2.1, that only asks for some coCartesian edges to exist.

## Main results

* `InfinityCat.exists_coCartesian_lift_homotopy_of_mono`: the lifting criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {X S : SSet.{u}}

/-- A vertex of the internal hom from `Δ[1]` is determined by its edge. -/
theorem ihomEdge_injective : Function.Injective (ihomEdge (X := X)) := fun v v' h => by
  have key : ∀ w : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌,
      uncurry (SSet.const (X := (Δ[0] : SSet.{u})) w) =
        fst _ _ ≫ lift (𝟙 Δ[1]) (SSet.const w) ≫ (ihom.ev Δ[1]).app X := fun w => by
    rw [uncurry_eq, ← Category.assoc, comp_lift, Category.comp_id, comp_const]
    congr 1
  have e := uncurry_injective ((key v).trans
    ((congrArg (fst _ _ ≫ ·) (SSet.yonedaEquiv.injective h)).trans (key v').symm))
  have e' := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm 0)
  simpa using e'

/-- Every edge is the edge of a vertex of the internal hom from `Δ[1]`. -/
theorem exists_ihomEdge_eq (e : X _⦋1⦌) :
    ∃ v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌, ihomEdge v = e :=
  ⟨(curry (fst (Δ[1] : SSet.{u}) Δ[0] ≫ SSet.yonedaEquiv.symm e)).app _
    (stdSimplex.obj₀Equiv.symm 0),
    by rw [ihomEdge_app, uncurry_curry, lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]⟩

/-- The source of the edge of a vertex of the internal hom from `Δ[1]` is the evaluation at the
vertex `0`. -/
theorem ihomEdge_δ_one_eq (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    X.δ 1 (ihomEdge v) =
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X).app _ v := by
  rw [ihomEdge]
  change X.map (SimplexCategory.δ 1).op (SSet.yonedaEquiv _) = _
  rw [yonedaEquiv_naturality, SSet.yonedaEquiv_comp, yonedaEquiv_map]
  change ((ihom.ev Δ[1]).app X).app _ (_, _) = ((ihom.ev Δ[1]).app X).app _ (_, _)
  refine congrArg _ (Prod.ext ?_ ?_)
  · refine stdSimplex.ext _ _ fun i => ?_
    fin_cases i
    rfl
  · change ((ihom (Δ[1] : SSet.{u})).obj X).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply]

variable {p : X ⟶ S} {A K : SSet.{u}}

/-- A homotopy `H` in `S` starting at `a ≫ p` lifts to a homotopy from `a` with coCartesian
components, extending such a lift given on a simplicial subset `i : A ⟶ K`, as soon as every
vertex of `K` outside of it has a coCartesian lift from `a` of its component. -/
theorem exists_coCartesian_lift_homotopy_of_mono [InnerFibration p] (i : A ⟶ K) [Mono i]
    (a : K ⟶ X) (H : Δ[1] ⊗ K ⟶ S) (g : Δ[1] ⊗ A ⟶ X)
    (hH : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ H = a ≫ p)
    (hg : g ≫ p = Δ[1] ◁ i ≫ H)
    (hg₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ g = i ≫ a)
    (hedge : ∀ k : A _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ g)))
    (hlift : ∀ k : K _⦋0⦌, k ∉ Set.range (i.app (op ⦋0⦌)) → ∃ e : X _⦋1⦌,
      X.δ 1 e = a.app _ k ∧ IsCoCartesianEdge p e ∧
        p.app _ e = SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ H)) :
    ∃ l : Δ[1] ⊗ K ⟶ X, l ≫ p = H ∧ Δ[1] ◁ i ≫ l = g ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ l = a ∧
        ∀ k : K _⦋0⦌,
          IsCoCartesianEdge p (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ l)) := by
  classical
  let R : K.Subcomplex := Subcomplex.range i
  let j : A ⟶ (R : SSet.{u}) := Subcomplex.toRange i
  have hj : j ≫ R.ι = i := Subcomplex.toRange_ι i
  have : IsIso j := inferInstance
  let c : (R : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X := inv j ≫ curry g
  have hjc : j ≫ c = curry g := IsIso.hom_inv_id_assoc j _
  -- the lifts at the new vertices, as vertices of the internal hom
  have hlift' : ∀ k : K _⦋0⦌, ∃ v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌,
      k ∉ R.obj (op ⦋0⦌) → X.δ 1 (ihomEdge v) = a.app _ k ∧ IsCoCartesianEdge p (ihomEdge v) ∧
        p.app _ (ihomEdge v) = SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ H) := fun k => by
    by_cases hk : k ∈ R.obj (op ⦋0⦌)
    · exact ⟨(exists_ihomEdge_eq (X.σ 0 (a.app _ k))).choose, fun h => absurd hk h⟩
    · obtain ⟨e, he⟩ := hlift k fun h => hk h
      obtain ⟨v, rfl⟩ := exists_ihomEdge_eq e
      exact ⟨v, fun _ => he⟩
  choose v hv using hlift'
  obtain ⟨c', hc', hc'v⟩ := exists_extension_vertices R c v
  let B : K.Subcomplex := R ⊔ vertexSkeleton K
  have hB : ∀ k : K _⦋0⦌, k ∈ B.obj (op ⦋0⦌) := fun k => Or.inr (mem_vertexSkeleton k)
  have hmap : ∀ w : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌,
      ihomEdge (((ihom (Δ[1] : SSet.{u})).map p).app _ w) = p.app _ (ihomEdge w) := fun w => by
    rw [ihomEdge, ihomEdge, ← SSet.yonedaEquiv_comp, Category.assoc, ← ihom.ev_naturality,
      lift_whiskerLeft_assoc, const_comp]
  have hjc' : (j ≫ Subcomplex.homOfLE (le_sup_left : R ≤ B)) ≫ c' = curry g := by
    rw [Category.assoc, hc', hjc]
  have hji : (j ≫ Subcomplex.homOfLE (le_sup_left : R ≤ B)) ≫ B.ι = i := by
    rw [Category.assoc, Subcomplex.homOfLE_ι, hj]
  -- maps out of `B` are determined on `A` and at the vertices
  have hext : ∀ {Y : SSet.{u}} (φ ψ : (B : SSet.{u}) ⟶ Y),
      (j ≫ Subcomplex.homOfLE (le_sup_left : R ≤ B)) ≫ φ =
        (j ≫ Subcomplex.homOfLE (le_sup_left : R ≤ B)) ≫ ψ →
      (∀ k, k ∉ R.obj (op ⦋0⦌) → φ.app _ ⟨k, hB k⟩ = ψ.app _ ⟨k, hB k⟩) → φ = ψ := by
    intro Y φ ψ h₁ h₂
    have hR : Subcomplex.homOfLE (le_sup_left : R ≤ B) ≫ φ =
        Subcomplex.homOfLE (le_sup_left : R ≤ B) ≫ ψ := by
      rw [← cancel_epi j, ← Category.assoc, h₁, Category.assoc]
    ext d ⟨x, hx | ⟨k, rfl⟩⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hR d) ⟨x, hx⟩
    · have e : φ.app _ ⟨k, hB k⟩ = ψ.app _ ⟨k, hB k⟩ := by
        by_cases hk : k ∈ R.obj (op ⦋0⦌)
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app hR _) ⟨k, hk⟩
        · exact h₂ k hk
      exact (NatTrans.naturality_apply φ (SimplexCategory.const d.unop ⦋0⦌ 0).op ⟨k, hB k⟩).trans
        ((congrArg _ e).trans
          (NatTrans.naturality_apply ψ (SimplexCategory.const d.unop ⦋0⦌ 0).op ⟨k, hB k⟩).symm)
  have hBp : c' ≫ (ihom (Δ[1] : SSet.{u})).map p = B.ι ≫ curry H := by
    refine hext _ _ ?_ fun k hk => ihomEdge_injective ?_
    · rw [← Category.assoc, hjc', ← Category.assoc, hji, ← curry_natural_right, hg,
        curry_natural_left]
    · refine (hmap _).trans ((congrArg (fun w => p.app _ (ihomEdge w)) (hc'v k (hB k) hk)).trans
        ((hv k hk).2.2.trans ?_))
      exact ((ihomEdge_app (curry H) k).trans (by rw [uncurry_curry])).symm
  have hB₀ : c' ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app X = B.ι ≫ a := by
    refine hext _ _ ?_ fun k hk => ?_
    · rw [← Category.assoc, hjc', ← Category.assoc _ B.ι, hji, ← hg₀, ← Category.assoc,
        comp_lift, comp_const, Category.comp_id]
      conv_rhs => rw [← uncurry_curry g, uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]
    · exact (ihomEdge_δ_one_eq _).symm.trans
        ((congrArg (fun w => X.δ 1 (ihomEdge w)) (hc'v k (hB k) hk)).trans (hv k hk).1)
  have hcomp : ∀ k : K _⦋0⦌, IsCoCartesianEdge p (ihomEdge (c'.app _ ⟨k, hB k⟩)) := fun k => by
    by_cases hk : k ∈ R.obj (op ⦋0⦌)
    · obtain ⟨k₀, rfl⟩ := hk
      have : c'.app _ ⟨i.app _ k₀, hB _⟩ = (curry g).app _ k₀ := by
        rw [← hjc']
        exact congrArg (c'.app _) (Subtype.ext rfl)
      rw [this, ihomEdge_app, uncurry_curry]
      exact hedge k₀
    · rw [hc'v k (hB k) hk]
      exact (hv k hk).2.1
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_lift_homotopy_zero (p := p) B hB (uncurry c') a H
    (by rw [uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp, ← hB₀, ← Category.assoc c',
      comp_lift, comp_const, Category.comp_id])
    (by rw [← uncurry_natural_right, hBp, uncurry_natural_left, uncurry_curry]) hH.symm
    fun n b _ _ => (congrArg (IsCoCartesianEdge p) (ihomEdge_app c' _)).mp (hcomp _)
  refine ⟨l, hl₃, ?_, hl₂, fun k => ?_⟩
  · rw [← hji, MonoidalCategory.whiskerLeft_comp, Category.assoc, hl₁, ← uncurry_natural_left,
      hjc', uncurry_curry]
  · have h := (congrArg (IsCoCartesianEdge p) (ihomEdge_app c' ⟨k, hB k⟩)).mp (hcomp k)
    rw [← hl₁, lift_whiskerLeft_assoc] at h
    exact h

end InfinityCat
