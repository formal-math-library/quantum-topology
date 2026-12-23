import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Transport of vertical homotopies from their end

For a coCartesian fibration over an arbitrary base, a homotopy over a constant homotopy of the
base with coCartesian, that is invertible, components extends along any monomorphism from a
prescribed end (`InfinityCat.Straightening.exists_vertical_homotopy_one_of_mono`): the counterpart
of `InfinityCat.IsCoCartesianFibration.exists_coCartesian_homotopy_of_mono` for the other end.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.Straightening

open MonoidalClosed MorphismProperty

variable {X S A K : SSet.{u}} {p : X ⟶ S}

/-- The value of a homotopy at its end. -/
noncomputable def endPoint (X : SSet.{u}) : (ihom (Δ[1] : SSet.{u})).obj X ⟶ X :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X

/-- The end of a homotopy, uncurried. -/
theorem comp_endPoint (a : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    a ≫ endPoint X =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ MonoidalClosed.uncurry a := by
  rw [endPoint, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp,
    ← Category.assoc, comp_lift, comp_const, Category.comp_id]

/-- The homotopies over constant homotopies of the base with coCartesian components. -/
noncomputable def verticalArrows (p : X ⟶ S) : ((ihom (Δ[1] : SSet.{u})).obj X).Subcomplex where
  obj Δ := {v | v ∈ (coCartesianArrows p).obj Δ ∧
    ((ihom Δ[1]).map p).app Δ v =
      (endPoint X ≫ p ≫ MonoidalClosed.curry (snd Δ[1] S)).app Δ v}
  map {U V} f v hv := ⟨(coCartesianArrows p).map f hv.1, by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hv.2]⟩

/-- A map to homotopies lands among the vertical ones exactly when it uncurries to a homotopy over
a constant one with coCartesian components. -/
theorem range_le_verticalArrows_iff (a : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    Subcomplex.range a ≤ verticalArrows p ↔
      (MonoidalClosed.uncurry a ≫ p = snd _ _ ≫ (a ≫ endPoint X) ≫ p ∧
        ∀ k : K _⦋0⦌, IsCoCartesianEdge p
          (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ MonoidalClosed.uncurry a))) := by
  have key : a ≫ (ihom Δ[1]).map p = a ≫ endPoint X ≫ p ≫ MonoidalClosed.curry (snd Δ[1] S) ↔
      MonoidalClosed.uncurry a ≫ p = snd _ _ ≫ (a ≫ endPoint X) ≫ p := by
    have e : MonoidalClosed.curry (snd Δ[1] K ≫ (a ≫ endPoint X) ≫ p) =
        a ≫ endPoint X ≫ p ≫ MonoidalClosed.curry (snd Δ[1] S) := by
      rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
        ← MonoidalClosed.curry_natural_left, ← whiskerLeft_snd]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← e, ← MonoidalClosed.uncurry_natural_right]
    constructor
    · intro h
      rw [h, MonoidalClosed.uncurry_curry]
    · intro h
      rw [← h, MonoidalClosed.curry_uncurry]
  constructor
  · intro h
    refine ⟨key.1 ?_, fun k => ?_⟩
    · ext Δ z
      exact (h Δ ⟨z, rfl⟩).2
    · rw [← ihomEdge_app]
      exact (vertex_mem_fullSubcomplex_iff _).1 (h _ ⟨k, rfl⟩).1
  · rintro ⟨h, hedge⟩ Δ _ ⟨z, rfl⟩
    refine ⟨range_le_fullSubcomplex a (fun k => ?_) Δ ⟨z, rfl⟩,
      ConcreteCategory.congr_hom (NatTrans.congr_app (key.2 h) Δ) z⟩
    change IsCoCartesianEdge p (ihomEdge (a.app _ k))
    rw [ihomEdge_app]
    exact hedge k

/-- Vertical homotopies extend from their end along boundary inclusions. -/
theorem exists_vertical_homotopy_one_boundary (hp : IsCoCartesianFibration p) (n : ℕ)
    (a : Δ[n] ⟶ X) (g : Δ[1] ⊗ (∂Δ[n] : SSet.{u}) ⟶ X)
    (hg : g ≫ p = snd _ _ ≫ ∂Δ[n].ι ≫ a ≫ p)
    (hg₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ g = ∂Δ[n].ι ≫ a)
    (hedge : ∀ k, IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ g))) :
    ∃ l : Δ[1] ⊗ Δ[n] ⟶ X, l ≫ p = snd _ _ ≫ a ≫ p ∧ Δ[1] ◁ ∂Δ[n].ι ≫ l = g ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l = a ∧
        ∀ k, IsCoCartesianEdge p
          (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ l)) := by
  rcases n with _ | m
  · refine ⟨snd _ _ ≫ a, by rw [Category.assoc], ?_, by rw [lift_snd_assoc, Category.id_comp],
      fun k => ?_⟩
    · refine hom_ext_of_forall_isEmpty (fun Δ => ⟨fun x => ?_⟩) _ _
      have h : ∀ B : (Δ[0] : SSet.{u}).Subcomplex, B = ⊥ → (B : SSet.{u}).obj Δ → False := by
        rintro _ rfl y
        exact y.2
      exact h _ boundary_zero x.2
    · rw [lift_snd_assoc, const_comp]
      have e : SSet.yonedaEquiv (SSet.const (a.app _ k) : Δ[1] ⟶ X) = X.σ 0 (a.app _ k) := by
        change X.map _ (a.app _ k) = X.map _ (a.app _ k)
        rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _]
      rw [e]
      exact isCoCartesianEdge_degenerateEdge hp _
  · have := SSet.ChainColimit.quasicategory_stdSimplex.{u} (m + 1)
    have hA : ∀ b : (Δ[m + 1] : SSet.{u}) _⦋0⦌, b ∈ ∂Δ[m + 1].obj (op ⦋0⦌) := fun b => by
      simp [boundary_obj_eq_univ]
    let sq := IsPullback.of_hasPullback p (a ≫ p)
    have : InnerFibration (pullback.snd p (a ≫ p)) := innerFibration_of_isPullback sq hp.1
    let g' := pullback.lift g (snd _ _ ≫ ∂Δ[m + 1].ι) (by rw [Category.assoc]; exact hg)
    let a' := pullback.lift (f := p) (g := a ≫ p) a (𝟙 Δ[m + 1]) (Category.id_comp _).symm
    have hg'₁ : g' ≫ pullback.fst p (a ≫ p) = g := pullback.lift_fst _ _ _
    have hg'₂ : g' ≫ pullback.snd p (a ≫ p) = snd _ _ ≫ ∂Δ[m + 1].ι := pullback.lift_snd _ _ _
    obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_lift_homotopy_one (p := pullback.snd p (a ≫ p)) ∂Δ[m + 1]
      hA g' a' (snd _ _)
      (pullback.hom_ext
        (by rw [Category.assoc, hg'₁, hg₁, Category.assoc, pullback.lift_fst])
        (by rw [Category.assoc, hg'₂, lift_snd_assoc, Category.id_comp, Category.assoc,
          pullback.lift_snd, Category.comp_id]))
      (by rw [hg'₂, whiskerLeft_snd])
      (by rw [pullback.lift_snd, lift_snd])
      (fun r b _ _ => by
        set k : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌ := ⟨_, hA
          ((Δ[m + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋r + 1⦌ (Fin.last _)).op b)⟩
        have hc : IsCoCartesianEdge (pullback.snd p (a ≫ p))
            (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ g')) :=
          IsCoCartesianEdge.of_isPullback sq (by
            rw [← SSet.yonedaEquiv_comp, Category.assoc, hg'₁]
            exact hedge k)
        refine hc.invStruct_of_degenerate (s := k.1) ?_
        rw [← SSet.yonedaEquiv_comp, Category.assoc, hg'₂, lift_snd_assoc, const_comp]
        change (Δ[m + 1] : SSet.{u}).map _ k.1 = (Δ[m + 1] : SSet.{u}).map _ k.1
        rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _])
    have hl₁' : Δ[1] ◁ ∂Δ[m + 1].ι ≫ l ≫ pullback.fst p (a ≫ p) = g := by
      rw [reassoc_of% hl₁, hg'₁]
    refine ⟨l ≫ pullback.fst _ _, by rw [Category.assoc, pullback.condition, reassoc_of% hl₃],
      hl₁', by rw [reassoc_of% hl₂, pullback.lift_fst], fun k => ?_⟩
    have h := hedge ⟨k, hA k⟩
    rw [← hl₁', lift_whiskerLeft_assoc] at h
    exact h

/-- **Transport of a vertical homotopy from its end**, relative to a monomorphism, with the
cylinder written as `Δ[1] ⊗ K`. -/
theorem exists_vertical_transport_one_of_mono (hp : IsCoCartesianFibration p) (i : A ⟶ K) [Mono i]
    (a : K ⟶ X) (g : Δ[1] ⊗ A ⟶ X) (hg : g ≫ p = snd _ _ ≫ i ≫ a ≫ p)
    (hg₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫ g = i ≫ a)
    (hedge : ∀ k : A _⦋0⦌, IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ g))) :
    ∃ l : Δ[1] ⊗ K ⟶ X, l ≫ p = snd _ _ ≫ a ≫ p ∧ Δ[1] ◁ i ≫ l = g ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ l = a ∧
        ∀ k : K _⦋0⦌, IsCoCartesianEdge p
          (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ l)) := by
  let π : (verticalArrows p : SSet.{u}) ⟶ X := (verticalArrows p).ι ≫ endPoint X
  have hπ : (monomorphisms SSet.{u}).rlp π := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {t b} sq => ?_⟩
    let t' := t ≫ (verticalArrows p).ι
    obtain ⟨h₁, h₂⟩ := (range_le_verticalArrows_iff (p := p) t').1
      (fun Δ => by rintro _ ⟨z, rfl⟩; exact (t.app Δ z).2)
    have ht : t' ≫ endPoint _ = ∂Δ[n].ι ≫ b := (Category.assoc _ _ _).trans sq.w
    rw [ht, Category.assoc] at h₁
    obtain ⟨l, hl₁, hl₂, hl₃, hl₄⟩ := exists_vertical_homotopy_one_boundary hp n b
      (MonoidalClosed.uncurry t') h₁ ((comp_endPoint t').symm.trans ht) h₂
    have hr : Subcomplex.range (MonoidalClosed.curry l) ≤ verticalArrows p := by
      rw [range_le_verticalArrows_iff, comp_endPoint, MonoidalClosed.uncurry_curry, hl₃]
      exact ⟨hl₁, hl₄⟩
    refine ⟨⟨⟨Subcomplex.lift (MonoidalClosed.curry l) hr, ?_, ?_⟩⟩⟩
    · rw [← cancel_mono (verticalArrows p).ι, Category.assoc, Subcomplex.lift_ι,
        ← MonoidalClosed.curry_natural_left, hl₂, MonoidalClosed.curry_uncurry]
    · rw [Subcomplex.lift_ι_assoc, comp_endPoint, MonoidalClosed.uncurry_curry, hl₃]
  have hr : Subcomplex.range (MonoidalClosed.curry g) ≤ verticalArrows p := by
    rw [range_le_verticalArrows_iff, comp_endPoint, MonoidalClosed.uncurry_curry, hg₁,
      Category.assoc]
    exact ⟨hg, hedge⟩
  have : HasLiftingProperty i π := hπ _ (monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.lift (MonoidalClosed.curry g) hr) i π a :=
    ⟨by rw [Subcomplex.lift_ι_assoc, comp_endPoint, MonoidalClosed.uncurry_curry, hg₁]⟩
  let L := sq.lift ≫ (verticalArrows p).ι
  have hL : L ≫ endPoint X = a := (Category.assoc _ _ _).trans sq.fac_right
  obtain ⟨h₁, h₂⟩ := (range_le_verticalArrows_iff (p := p) L).1
    (fun Δ => by rintro _ ⟨z, rfl⟩; exact (sq.lift.app Δ z).2)
  refine ⟨MonoidalClosed.uncurry L, hL ▸ h₁, ?_, (comp_endPoint L).symm.trans hL, h₂⟩
  rw [← MonoidalClosed.uncurry_natural_left, sq.fac_left_assoc, Subcomplex.lift_ι,
    MonoidalClosed.uncurry_curry]

/-- **Transport of a vertical homotopy from its end**, relative to a monomorphism `i : A ⟶ K`: a
homotopy on `A` over a constant homotopy of the base, with coCartesian components, ending at the
restriction of `a : K ⟶ X`, extends to one on `K` ending at `a`. -/
theorem exists_vertical_homotopy_one_of_mono (hp : IsCoCartesianFibration p) (i : A ⟶ K) [Mono i]
    (a : K ⟶ X) (g : A ⊗ Δ[1] ⟶ X) (hg : g ≫ p = fst _ _ ≫ i ≫ a ≫ p)
    (hg₁ : ι₁ ≫ g = i ≫ a)
    (hedge : ∀ k : A _⦋0⦌, IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g))) :
    ∃ G : K ⊗ Δ[1] ⟶ X, G ≫ p = fst _ _ ≫ a ≫ p ∧ i ▷ Δ[1] ≫ G = g ∧ ι₁ ≫ G = a ∧
      ∀ k : K _⦋0⦌, IsCoCartesianEdge p
        (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G)) := by
  have hswap : ∀ T : SSet.{u}, lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 T) ≫
      lift (snd Δ[1] T) (fst Δ[1] T) = ι₁ := fun T =>
    CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst, lift_snd, ι₁_fst])
      (by rw [Category.assoc, lift_snd, lift_fst, ι₁_snd])
  obtain ⟨l, hl₁, hl₂, hl₃, hl₄⟩ := exists_vertical_transport_one_of_mono hp i a
    (lift (snd Δ[1] A) (fst Δ[1] A) ≫ g)
    (by rw [Category.assoc, hg, lift_fst_assoc]) (by rw [← Category.assoc, hswap, hg₁])
    (fun k => by
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
      exact hedge k)
  refine ⟨lift (snd _ _) (fst _ _) ≫ l, by rw [Category.assoc, hl₁, lift_snd_assoc], ?_, ?_,
    fun k => ?_⟩
  · have h : i ▷ Δ[1] ≫ lift (snd K Δ[1]) (fst K Δ[1]) =
        lift (snd A Δ[1]) (fst A Δ[1]) ≫ Δ[1] ◁ i :=
      CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst, whiskerRight_snd, Category.assoc, whiskerLeft_fst,
          lift_fst])
        (by rw [Category.assoc, lift_snd, whiskerRight_fst, Category.assoc, whiskerLeft_snd,
          lift_snd_assoc])
    rw [← Category.assoc, h, Category.assoc, hl₂, ← Category.assoc, comp_lift, lift_snd, lift_fst,
      lift_fst_snd, Category.id_comp]
  · rw [← Category.assoc, comp_lift, ι₁_snd, ι₁_fst]
    exact hl₃
  · rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
    exact hl₄ k

end InfinityCat.Straightening
