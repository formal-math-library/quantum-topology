import Canon.Lemmas.GeometricCanonicalBasis.ConstructibleFunctor
import Canon.Lemmas.GeometricCanonicalBasis.GoodMorphismLocal
import Canon.Lemmas.GeometricCanonicalBasis.ImageMapSmooth
import Canon.Lemmas.GeometricCanonicalBasis.InducedComplex
import Canon.Lemmas.GeometricCanonicalBasis.ShiftSumsBasis
import Canon.Lemmas.GeometricCanonicalBasis.SimpleExamples
import Canon.Lemmas.GeometricCanonicalBasis.TensorPullback
import Canon.Lemmas.GeometricCanonicalBasis.TwoStepFlag

/-!
# The unit of Lusztig's induction

If one of the graded vector spaces `T` and `W` is zero, every representation is part of an exact
sequence `0 → W → V → T → 0` in a natural way. So the constant sheaf on the space of representations
on zero, which is a point, is a unit for Lusztig's induction.

## Main results

* `AdicComplex.IsInduced.nonempty_iso_of_right`, `AdicComplex.IsInduced.nonempty_iso_of_left`: what
  the constant sheaf of the point and another complex induce.
* `isInduced_zeroSection`: the constant sheaf of the origin is induced from itself.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {t w : I → ℕ} {S : Scheme.{u}}

section Sequence

/-- The exact sequence `0 → 0 → T → T → 0` of a representation on `T`. -/
noncomputable def quotSequence (x : S ⟶ repSpace out inn k t) : RepSequence out inn k t 0 S where
  sub := AffineSpace.homOfVector (x ≫ (repSpace out inn k t ↘ Spec (.of k))) fun a => a.2.1.elim0
  mid := x
  quot := x
  inc i := 0
  proj i := (1 : Matrix (Fin (t i)) (Fin (t i)) _)
  sub_over := AffineSpace.homOfVector_over _ _
  quot_over := rfl
  mid_mul_inc h := Matrix.ext fun _ b => b.elim0
  proj_mul_mid h := (Matrix.one_mul _).trans (Matrix.mul_one _).symm
  proj_mul_inc i := Matrix.ext fun _ b => b.elim0
  injective i s _ _ _ := funext fun b => b.elim0
  surjective i s v := ⟨v, by
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact Matrix.one_mulVec v⟩

/-- Equal dimension vectors have the same space of representations over the base field. -/
theorem eqToHom_repSpace_over {d d' : I → ℕ} (e : d = d') :
    eqToHom (congrArg (repSpace out inn k) e) ≫ (repSpace out inn k d' ↘ Spec (.of k)) =
      repSpace out inn k d ↘ Spec (.of k) := by
  subst e
  exact Category.id_comp _

/-- Equal dimension vectors have the same representations. -/
theorem pointMatrix_comp_eqToHom {d d' : I → ℕ} (e : d = d') (x : S ⟶ repSpace out inn k d)
    (h : Ω) : pointMatrix (x ≫ eqToHom (congrArg (repSpace out inn k) e)) h =
      (pointMatrix x h).submatrix (finCongr (congrFun e.symm _))
        (finCongr (congrFun e.symm _)) := by
  subst e
  exact congrArg (pointMatrix · h) (Category.comp_id x)

/-- The exact sequence `0 → W → W → 0 → 0` of a representation on `W`. -/
noncomputable def subSequence (x : S ⟶ repSpace out inn k w) : RepSequence out inn k 0 w S where
  sub := x
  mid := x ≫ eqToHom (congrArg (repSpace out inn k) (zero_add w).symm)
  quot := AffineSpace.homOfVector (x ≫ (repSpace out inn k w ↘ Spec (.of k))) fun a => a.2.1.elim0
  inc i := (1 : Matrix _ _ _).submatrix (finCongr (congrFun (zero_add w) i)) (Equiv.refl _)
  proj i := 0
  sub_over := by rw [Category.assoc, eqToHom_repSpace_over (zero_add w).symm]
  quot_over := by
    rw [Category.assoc, eqToHom_repSpace_over (zero_add w).symm, AffineSpace.homOfVector_over]
  mid_mul_inc h := by
    rw [pointMatrix_comp_eqToHom (zero_add w).symm, Matrix.submatrix_mul_equiv, Matrix.mul_one]
    refine Eq.symm ((congrArg _ (Matrix.submatrix_id_id _).symm).trans
      ((Matrix.submatrix_mul_equiv 1 (pointMatrix x h) _ (Equiv.refl _) _).trans ?_))
    rw [Matrix.one_mul]
    rfl
  proj_mul_mid h := Matrix.ext fun a _ => a.elim0
  proj_mul_inc i := Matrix.ext fun a _ => a.elim0
  injective i s v v' h := by
    rw [← Matrix.submatrix_map, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.submatrix_mulVec_equiv, Matrix.submatrix_mulVec_equiv, Matrix.one_mulVec,
      Matrix.one_mulVec] at h
    exact (finCongr (congrFun (zero_add w) i)).surjective.injective_comp_right h
  surjective i s v := ⟨0, funext fun b => b.elim0⟩

/-- In an exact sequence `0 → 0 → V → T → 0` the matrices on `V` vanish if and only if those on `T`
do. -/
theorem RepSequence.pointMatrix_mid_eq_zero_iff (q : RepSequence out inn k t 0 S) :
    (∀ h, pointMatrix q.mid h = 0) ↔ ∀ h, pointMatrix q.quot h = 0 := by
  have key (i : I) (s : S) : ∃ C, (q.proj i).map (S.presheaf.germ ⊤ s trivial) * C = 1 ∧
      C * (q.proj i).map (S.presheaf.germ ⊤ s trivial) = 1 := by
    obtain ⟨L, C, h⟩ := (q.isExactPair i).exists_isSplitting (by simp) s
    refine ⟨C, h.mul_section, Eq.trans ?_ h.add⟩
    rw [show (q.inc i).map (S.presheaf.germ ⊤ s trivial) * L = 0 from
      Matrix.ext fun _ _ => (Matrix.mul_apply).trans
        (Finset.sum_eq_zero fun (c : Fin 0) _ => c.elim0), zero_add]
  have e (h : Ω) (s : S) := congrArg (Matrix.map · (S.presheaf.germ ⊤ s trivial)) (q.proj_mul_mid h)
  simp only [Matrix.map_mul] at e
  have h₀ {a b : ℕ} {M : Matrix (Fin a) (Fin b) Γ(S, ⊤)}
      (h : ∀ s : S, M.map (S.presheaf.germ ⊤ s trivial) = 0) : M = 0 :=
    Matrix.ext fun i j => section_ext fun s =>
      (congrFun (congrFun (h s) i) j).trans (map_zero _).symm
  refine ⟨fun hq h => h₀ fun s => ?_, fun hq h => h₀ fun s => ?_⟩
  · obtain ⟨C, hC, -⟩ := key (out h) s
    rw [← Matrix.mul_one (Matrix.map _ _), ← hC, ← Matrix.mul_assoc, ← e, hq,
      Matrix.map_zero _ (map_zero _), Matrix.mul_zero, Matrix.zero_mul]
  · obtain ⟨C, -, hC⟩ := key (inn h) s
    rw [← Matrix.one_mul (Matrix.map _ _), ← hC, Matrix.mul_assoc, e, hq,
      Matrix.map_zero _ (map_zero _), Matrix.zero_mul, Matrix.mul_zero]

/-- In an exact sequence `0 → 0 → V → T → 0` the representation on `V` is zero if and only if that
on `T` is. -/
theorem RepSequence.mid_eq_iff (q : RepSequence out inn k t 0 S) (y : S ⟶ Spec (.of k)) :
    q.mid = y ≫ zeroSection out inn k ↔ q.quot = y ≫ zeroSection out inn k := by
  have h {x : S ⟶ repSpace out inn k t} : x = y ≫ zeroSection out inn k ↔
      x ≫ (repSpace out inn k t ↘ Spec (.of k)) = y ∧ ∀ h, pointMatrix x h = 0 := by
    refine ⟨?_, fun ⟨h₁, h₂⟩ => hom_repSpace_ext ?_ fun a => ?_⟩
    · rintro rfl
      exact ⟨by rw [Category.assoc, zeroSection_comp, Category.comp_id],
        pointMatrix_comp_zeroSection y⟩
    · rw [h₁, Category.assoc, zeroSection_comp, Category.comp_id]
    · rw [h₂, pointMatrix_comp_zeroSection]
  exact h.trans ((and_congr (by rw [q.quot_over]; rfl) q.pointMatrix_mid_eq_zero_iff).trans h.symm)

end Sequence

variable [Finite I] [Finite Ω] {ℓ : ℕ} [Fact ℓ.Prime]

namespace AdicComplex.IsInduced

/-- If every representation on `V` has exactly one stable subspace of the dimension of `W`, a
complex induced from `A` and `B` comes, up to the shift, from a complex `N` on the space of
representations on `V` with the following property: on every family of exact sequences the inverse
image of `N` is the tensor product of those of `A` and `B`. -/
theorem exists_isTensorProduct [IsIso (flagMap out inn k (t + w) ![t, w])]
    {A : AdicComplex ℓ (repSpace out inn k t)} {B : AdicComplex ℓ (repSpace out inn k w)}
    {C : AdicComplex ℓ (repSpace out inn k (t + w))} (h : A.IsInduced B C)
    (hA : A.IsConstructible) (hB : B.IsConstructible) :
    ∃ N : AdicComplex ℓ (repSpace out inn k (t + w)),
      Nonempty (C ≅ N⟦(inductionShift out inn t w : ℤ)⟧) ∧
        ∀ {S : Scheme.{u}} (q : RepSequence out inn k t w S),
          ((AdicComplex.pullback ℓ q.quot).obj A).IsTensorProduct
            ((AdicComplex.pullback ℓ q.sub).obj B) ((AdicComplex.pullback ℓ q.mid).obj N) := by
  obtain ⟨M, -, hM, e⟩ := h
  refine ⟨_, e, fun {S} q => ?_⟩
  obtain ⟨f, rfl⟩ := (pullback_universalSequence_bijective S).2 q
  obtain ⟨a, ha⟩ := (hA.pullback (quotMap out inn k t w)).1
  obtain ⟨b, hb⟩ := (hB.pullback (subMap out inn k t w)).1
  have : ((AdicComplex.pullback ℓ (quotMap out inn k t w)).obj A).obj.IsLE a := ⟨ha.1⟩
  have : ((AdicComplex.pullback ℓ (subMap out inn k t w)).obj B).obj.IsLE b := ⟨hb.1⟩
  let F := flagMap out inn k (t + w) ![t, w]
  let adj := AdicComplex.pullbackPushforwardAdjunction ℓ F
  have hF : (f ≫ imageMap out inn k t w) ≫ F =
      ((universalSequence out inn k t w).pullback f).mid := by
    rw [Category.assoc, imageMap_comp_flagMap]
    rfl
  exact (hM.pullback f a b).of_iso ((AdicComplex.pullbackComp ℓ f _).app A)
    ((AdicComplex.pullbackComp ℓ f _).app B) ((AdicComplex.pullbackComp ℓ f _).app M ≪≫
      (AdicComplex.pullback ℓ _).mapIso (asIso (adj.counit.app M)).symm ≪≫
        (AdicComplex.pullbackComp ℓ _ F).app _ ≪≫ (eqToIso (by rw [hF])).app _)

/-- If `W` is zero, the complex `A` and the constant sheaf induce nothing but `A`. -/
theorem nonempty_iso_of_right {A C : AdicComplex ℓ (repSpace out inn k t)}
    (hA : A.IsConstructible) (h : IsInduced (w := 0) A (.constant ℓ _) C) : Nonempty (C ≅ A) := by
  have : IsIso (flagMap out inn k (t + 0) ![t, 0]) :=
    isIso_flagMap_of_forall out inn k (fun _ => .inr rfl) fun _ => .inl rfl
  obtain ⟨N, ⟨e⟩, hN⟩ := h.exists_isTensorProduct hA isConstructible_constant
  obtain ⟨n, hn⟩ := hA.1
  have : A.obj.IsLE n := ⟨hn.1⟩
  obtain ⟨e'⟩ := (hN (quotSequence (𝟙 _))).symm.nonempty_iso (A.isTensorProduct_constant_left n)
    (AdicComplex.pullbackConstantIso ℓ _) ((AdicComplex.pullbackId ℓ).app A)
  have hs : (inductionShift out inn t 0 : ℤ) = 0 := by simp [inductionShift_eq]
  exact ⟨e ≪≫ eqToIso (by rw [hs]) ≪≫ (shiftFunctorZero _ ℤ).app N ≪≫
    ((AdicComplex.pullbackId ℓ).app N).symm ≪≫ e'⟩

/-- If `T` is zero, the constant sheaf and the complex `B` induce nothing but `B`. -/
theorem nonempty_iso_of_left {B : AdicComplex ℓ (repSpace out inn k w)} (hB : B.IsConstructible)
    {C : AdicComplex ℓ (repSpace out inn k (0 + w))}
    (h : IsInduced (t := 0) (.constant ℓ _) B C) : Nonempty (C ≅
      (AdicComplex.pullback ℓ (eqToHom (congrArg (repSpace out inn k) (zero_add w)))).obj B) := by
  have : IsIso (flagMap out inn k (0 + w) ![0, w]) :=
    isIso_flagMap_of_forall out inn k (fun _ => .inl rfl) fun _ => .inr rfl
  let x := eqToHom (congrArg (repSpace out inn k) (zero_add w))
  obtain ⟨N, ⟨e⟩, hN⟩ := h.exists_isTensorProduct isConstructible_constant hB
  obtain ⟨n, hn⟩ := (hB.pullback x).1
  have : ((AdicComplex.pullback ℓ x).obj B).obj.IsLE n := ⟨hn.1⟩
  obtain ⟨e'⟩ := (hN (subSequence x)).nonempty_iso
    (((AdicComplex.pullback ℓ x).obj B).isTensorProduct_constant_left n)
    (AdicComplex.pullbackConstantIso ℓ _) (.refl _)
  have hs : (inductionShift out inn 0 w : ℤ) = 0 := by simp [inductionShift_eq]
  have hx : (subSequence x).mid = 𝟙 _ := eqToHom_trans _ _
  exact ⟨e ≪≫ eqToIso (by rw [hs]) ≪≫ (shiftFunctorZero _ ℤ).app N ≪≫
    ((AdicComplex.pullbackId ℓ).app N).symm ≪≫ (eqToIso (by rw [hx])).app N ≪≫ e'⟩

end AdicComplex.IsInduced

/-- If `W` is zero, the constant sheaf of the origin is induced from itself and the constant
sheaf. -/
theorem isInduced_zeroSection [IsAlgClosed k] :
    AdicComplex.IsInduced (w := 0)
      ((AdicComplex.pushforward ℓ (zeroSection out inn k (d := t))).obj (.constant ℓ _))
      (.constant ℓ _)
      ((AdicComplex.pushforward ℓ (zeroSection out inn k (d := t))).obj (.constant ℓ _)) := by
  let F := flagMap out inn k (t + 0) ![t, 0]
  let z := zeroSection out inn k (d := t)
  let K := (AdicComplex.pushforward ℓ z).obj (.constant ℓ _)
  let q := quotMap out inn k t 0
  let u := universalSequence out inn k t 0
  have : IsIso F := isIso_flagMap_of_forall out inn k (fun _ => .inr rfl) fun _ => .inl rfl
  have := isNoetherian_repSpace out inn k (d := t)
  have : IsClosedImmersion z := isClosedImmersion_of_comp_eq_id _ _ zeroSection_comp
  have hK : K.IsSimplePerverse := isSimplePerverse_pushforward_of_comp_eq_id zeroSection_comp
  have sq : IsPullback (pullback.fst z q) (pullback.snd z q) z q := .of_hasPullback _ _
  have sq' : IsPullback (pullback.fst z q) (pullback.snd z q) z u.mid := by
    have h {T : Scheme.{u}} (x : T ⟶ Spec (.of k)) (y : T ⟶ sequenceScheme out inn k t 0) :
        x ≫ z = y ≫ u.mid ↔ x ≫ z = y ≫ q :=
      eq_comm.trans (((u.pullback y).mid_eq_iff x).trans eq_comm)
    exact isPullback_of_existsUnique ((h _ _).2 sq.w) fun T x y hxy =>
      ⟨sq.lift x y ((h _ _).1 hxy), ⟨sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩, fun l hl =>
        sq.hom_ext (hl.1.trans (sq.lift_fst _ _ _).symm) (hl.2.trans (sq.lift_snd _ _ _).symm)⟩
  have := AdicComplex.isIso_baseChange_of_isClosedImmersion sq (AdicComplex.constant ℓ _)
  have := AdicComplex.isIso_baseChange_of_isClosedImmersion sq' (AdicComplex.constant ℓ _)
  let M := (AdicComplex.pushforward ℓ (inv F)).obj K
  let e : (AdicComplex.pushforward ℓ F).obj M ≅ K :=
    (AdicComplex.pushforwardComp ℓ (inv F) F).app K ≪≫
      (eqToIso (congrArg _ (IsIso.inv_hom_id F))).app K ≪≫ (AdicComplex.pushforwardId ℓ).app K
  let e' : (AdicComplex.pullback ℓ q).obj K ≅
      (AdicComplex.pullback ℓ (imageMap out inn k t 0)).obj M :=
    asIso ((AdicComplex.baseChange sq.w).app _) ≪≫
      (asIso ((AdicComplex.baseChange sq'.w).app _)).symm ≪≫
      (eqToIso (congrArg (AdicComplex.pullback ℓ)
        (imageMap_comp_flagMap out inn k t 0).symm)).app K ≪≫
      ((AdicComplex.pullbackComp ℓ (imageMap out inn k t 0) F).app K).symm ≪≫
      (AdicComplex.pullback ℓ _).mapIso ((AdicComplex.pullback ℓ F).mapIso e.symm ≪≫
        asIso ((AdicComplex.pullbackPushforwardAdjunction ℓ F).counit.app M))
  obtain ⟨n, hn⟩ := (hK.isPerverse.isConstructible.pullback q).1
  have : ((AdicComplex.pullback ℓ q).obj K).obj.IsLE n := ⟨hn.1⟩
  have hs : (inductionShift out inn t 0 : ℤ) = 0 := by simp [inductionShift_eq]
  exact ⟨M, le_shiftSums _ _ (isSimplePerverse_pushforward (inv F) hK),
    (AdicComplex.isTensorProduct_constant_left _ n).symm.of_iso (.refl _)
      (AdicComplex.pullbackConstantIso ℓ _).symm e',
    ⟨e.symm ≪≫ ((shiftFunctorZero _ ℤ).app _).symm ≪≫ eqToIso (by rw [hs])⟩⟩

end ComparisonTheorems.GeometricCanonicalBasis
