import Canon.Lemmas.InfinityCat.CoCartesianTransport

/-!
# Transport along a homotopy relative to a simplicial subset

For a coCartesian fibration `p : X ⟶ S`, a coCartesian lift of a homotopy in `S` given on a
simplicial subset `A` of `K` extends to `K`, with any prescribed start
(`InfinityCat.IsCoCartesianFibration.exists_coCartesian_homotopy_of_mono`): the relative form of
`InfinityCat.IsCoCartesianFibration.exists_coCartesian_homotopy`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MonoidalClosed MorphismProperty

variable {X S A K : SSet.{u}} {p : X ⟶ S}

/-- Transport along a homotopy, relative to a monomorphism `i : A ⟶ K`, with the cylinder
written as `Δ[1] ⊗ K`. -/
theorem IsCoCartesianFibration.exists_transport_of_mono (hp : IsCoCartesianFibration p)
    (i : A ⟶ K) [Mono i] (a : K ⟶ X) (H : Δ[1] ⊗ K ⟶ S) (g : Δ[1] ⊗ A ⟶ X)
    (hH : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ H = a ≫ p)
    (hg : g ≫ p = Δ[1] ◁ i ≫ H)
    (hg₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ g = i ≫ a)
    (hedge : ∀ k : A _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ g))) :
    ∃ l : Δ[1] ⊗ K ⟶ X, l ≫ p = H ∧ Δ[1] ◁ i ≫ l = g ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ l = a ∧
        ∀ k : K _⦋0⦌,
          IsCoCartesianEdge p (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ l)) := by
  let i₀ := (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i₀ p
  have hq : (monomorphisms SSet.{u}).rlp ((coCartesianArrows p).ι ≫ sq₁₃.π) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {t b} sq ↦ ?_⟩
    obtain ⟨l, h₁, h₂⟩ := hp.exists_lift_boundary sq₁₃ n t b sq.w
    exact ⟨⟨⟨l, h₁, h₂⟩⟩⟩
  have hw : ∀ T : SSet.{u}, i₀ ▷ T = snd (Λ[1, 0] : SSet.{u}) T ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) := fun T => by
    have hi₀ : i₀ = SSet.const (stdSimplex.obj₀Equiv.symm 0) := horn_one_zero_ι
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [whiskerRight_fst, hi₀, comp_const, Category.assoc, lift_fst, comp_const]
    · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
  have hcompat : MonoidalClosed.curry (snd (Λ[1, 0] : SSet.{u}) K ≫ a) ≫
      (ihom (Λ[1, 0] : SSet.{u})).map p =
      MonoidalClosed.curry H ≫ (MonoidalClosed.pre i₀).app S := by
    have e : (snd (Λ[1, 0] : SSet.{u}) K ≫ a) ≫ p = (i₀ ▷ K) ≫ H := by
      rw [Category.assoc, ← hH, hw, Category.assoc]
    exact (MonoidalClosed.curry_natural_right _ p).symm.trans
      ((congrArg MonoidalClosed.curry e).trans (MonoidalClosed.curry_pre_app i₀ _).symm)
  let bK : K ⟶ sq₁₃.pt := sq₁₃.isPullback.lift _ _ hcompat
  have hb₁ : bK ≫ sq₁₃.fst = MonoidalClosed.curry (snd (Λ[1, 0] : SSet.{u}) K ≫ a) :=
    sq₁₃.isPullback.lift_fst _ _ _
  have hb₂ : bK ≫ sq₁₃.snd = MonoidalClosed.curry H :=
    sq₁₃.isPullback.lift_snd _ _ _
  -- the map on the simplicial subset
  let t : A ⟶ (coCartesianArrows p : SSet.{u}) :=
    Subcomplex.lift (MonoidalClosed.curry g) (range_le_fullSubcomplex _ fun k => by
      change IsCoCartesianEdge p (ihomEdge _)
      rw [ihomEdge_app, MonoidalClosed.uncurry_curry]
      exact hedge k)
  have ht : t ≫ (coCartesianArrows p).ι = MonoidalClosed.curry g := Subcomplex.lift_ι _ _
  have htb : t ≫ (coCartesianArrows p).ι ≫ sq₁₃.π = i ≫ bK := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sq₁₃.π) ht).trans ?_)
    apply sq₁₃.isPullback.hom_ext
    · refine ((Category.assoc _ _ _).trans (congrArg (MonoidalClosed.curry g ≫ ·) sq₁₃.π_fst)).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (i ≫ ·) hb₁)).symm)
      refine (MonoidalClosed.curry_pre_app i₀ _).trans
        (Eq.trans ?_ (MonoidalClosed.curry_natural_left i _))
      rw [hw, Category.assoc, hg₀, whiskerLeft_snd_assoc]
    · refine ((Category.assoc _ _ _).trans (congrArg (MonoidalClosed.curry g ≫ ·) sq₁₃.π_snd)).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (i ≫ ·) hb₂)).symm)
      refine (MonoidalClosed.curry_natural_right _ p).symm.trans
        (Eq.trans ?_ (MonoidalClosed.curry_natural_left i _))
      rw [hg]
  have : HasLiftingProperty i ((coCartesianArrows p).ι ≫ sq₁₃.π) :=
    hq _ (monomorphisms.infer_property _)
  have sq : CommSq t i ((coCartesianArrows p).ι ≫ sq₁₃.π) bK := ⟨htb⟩
  let l : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X := sq.lift ≫ (coCartesianArrows p).ι
  have hl : l ≫ sq₁₃.π = bK := (Category.assoc _ _ _).trans sq.fac_right
  refine ⟨MonoidalClosed.uncurry l, ?_, ?_, ?_, fun k ↦ ?_⟩
  · have e₂ : l ≫ (ihom (Δ[1] : SSet.{u})).map p = MonoidalClosed.curry H :=
      (congrArg (l ≫ ·) sq₁₃.π_snd.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ sq₁₃.snd) hl).trans hb₂))
    exact (MonoidalClosed.uncurry_natural_right l p).symm.trans
      ((congrArg MonoidalClosed.uncurry e₂).trans (MonoidalClosed.uncurry_curry _))
  · have e₀ : i ≫ l = MonoidalClosed.curry g := by
      rw [← ht, ← sq.fac_left, Category.assoc]
    exact (MonoidalClosed.uncurry_natural_left i l).symm.trans
      ((congrArg MonoidalClosed.uncurry e₀).trans (MonoidalClosed.uncurry_curry _))
  · have e₁ : l ≫ (MonoidalClosed.pre i₀).app X =
        MonoidalClosed.curry (snd (Λ[1, 0] : SSet.{u}) K ≫ a) :=
      (congrArg (l ≫ ·) sq₁₃.π_fst.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ sq₁₃.fst) hl).trans hb₁))
    have h' : (i₀ ▷ K) ≫ MonoidalClosed.uncurry l = snd (Λ[1, 0] : SSet.{u}) K ≫ a :=
      (MonoidalClosed.uncurry_pre_app X l i₀).symm.trans
        ((congrArg MonoidalClosed.uncurry e₁).trans (MonoidalClosed.uncurry_curry _))
    have h'' : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) =
        lift (SSet.const hornZeroVertex) (𝟙 K) ≫ (i₀ ▷ K) := by
      rw [lift_whiskerRight, const_comp]
      rfl
    rw [h'', Category.assoc, h', lift_snd_assoc, Category.id_comp]
  · rw [← ihomEdge_app]
    exact (vertex_mem_fullSubcomplex_iff _).1 (sq.lift.app _ k).2

/-- Transport along a homotopy, relative to a monomorphism `i : A ⟶ K`: a coCartesian lift on
`A` of the restriction of a homotopy `H` in `S`, which starts at the restriction of a map
`a : K ⟶ X` over the start of `H`, extends to a coCartesian lift of `H` that starts at `a`. -/
theorem IsCoCartesianFibration.exists_coCartesian_homotopy_of_mono
    (hp : IsCoCartesianFibration p) (i : A ⟶ K) [Mono i] (a : K ⟶ X) (H : K ⊗ Δ[1] ⟶ S)
    (g : A ⊗ Δ[1] ⟶ X) (hH : ι₀ ≫ H = a ≫ p) (hg : g ≫ p = i ▷ Δ[1] ≫ H)
    (hg₀ : ι₀ ≫ g = i ≫ a)
    (hedge : ∀ k : A _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g))) :
    ∃ G : K ⊗ Δ[1] ⟶ X, G ≫ p = H ∧ i ▷ Δ[1] ≫ G = g ∧ ι₀ ≫ G = a ∧
      ∀ k : K _⦋0⦌,
        IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G)) := by
  have hswap : ∀ T : SSet.{u}, lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫
      lift (snd Δ[1] T) (fst Δ[1] T) = ι₀ := fun T => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, lift_snd, ι₀_fst]
    · rw [Category.assoc, lift_snd, lift_fst, ι₀_snd]
  have hedge' : ∀ (T : SSet.{u}) (G' : T ⊗ Δ[1] ⟶ X) (k : T _⦋0⦌),
      lift (𝟙 Δ[1]) (SSet.const k) ≫ lift (snd Δ[1] T) (fst Δ[1] T) ≫ G' =
        lift (SSet.const k) (𝟙 Δ[1]) ≫ G' := fun T G' k => by
    rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
  have hi : Δ[1] ◁ i ≫ lift (snd Δ[1] K) (fst Δ[1] K) =
      lift (snd Δ[1] A) (fst Δ[1] A) ≫ i ▷ Δ[1] := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, whiskerLeft_snd, Category.assoc, whiskerRight_fst,
        lift_fst_assoc]
    · rw [Category.assoc, lift_snd, whiskerLeft_fst, Category.assoc, whiskerRight_snd, lift_snd]
  obtain ⟨l, hl₁, hl₂, hl₃, hl₄⟩ := hp.exists_transport_of_mono i a
    (lift (snd Δ[1] K) (fst Δ[1] K) ≫ H) (lift (snd Δ[1] A) (fst Δ[1] A) ≫ g)
    (by rw [← Category.assoc, hswap, hH])
    (by rw [Category.assoc, hg, ← Category.assoc, ← hi, Category.assoc])
    (by rw [← Category.assoc, hswap, hg₀])
    (fun k => by rw [hedge']; exact hedge k)
  have hinv : ∀ T : SSet.{u}, lift (snd T Δ[1]) (fst T Δ[1]) ≫ lift (snd Δ[1] T) (fst Δ[1] T) =
      𝟙 _ := fun T => by
    rw [comp_lift, lift_snd, lift_fst, lift_fst_snd]
  refine ⟨lift (snd _ _) (fst _ _) ≫ l, ?_, ?_, ?_, fun k ↦ ?_⟩
  · rw [Category.assoc, hl₁, ← Category.assoc, hinv, Category.id_comp]
  · have h : i ▷ Δ[1] ≫ lift (snd K Δ[1]) (fst K Δ[1]) =
        lift (snd A Δ[1]) (fst A Δ[1]) ≫ Δ[1] ◁ i := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, whiskerRight_snd, Category.assoc, whiskerLeft_fst, lift_fst]
      · rw [Category.assoc, lift_snd, whiskerRight_fst, Category.assoc, whiskerLeft_snd,
          lift_snd_assoc]
    rw [← Category.assoc, h, Category.assoc, hl₂, ← Category.assoc, hinv, Category.id_comp]
  · rw [← Category.assoc, comp_lift, ι₀_snd, ι₀_fst]
    exact hl₃
  · have hk : lift (SSet.const k) (𝟙 Δ[1]) ≫ lift (snd _ _) (fst _ _) ≫ l =
        lift (𝟙 Δ[1]) (SSet.const k) ≫ l := by
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
    rw [hk]
    exact hl₄ k

end InfinityCat
