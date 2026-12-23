/-
Descent for push-outs of hypercoverings.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Additivity.LevelMap
import Canon.Lemmas.FurtherNotions.WeightFiltration.Additivity.RelativeHomeomorphism
import Canon.Lemmas.FurtherNotions.WeightFiltration.Additivity.Square
import Canon.Lemmas.FurtherNotions.WeightFiltration.RegularSpace.Basic

/-!
# Push-outs of hypercoverings

Let `f : T' → T` be a regular map of spaces that is bijective off the closed subspace `B` of `T`,
with preimage `B'`.  Let `R → Q` be a map of hypercoverings of `B'` and `B` over `f`, and let the
hypercovering `P` of `T'` be an extension of `R`.  The extension of `Q` with the same new points is
the push-out of `P` and `Q` over `R`.  It need not be a hypercovering of `T`, but its cohomology is
that of `T`.

## Main definitions

* `FurtherNotions.WeightFiltration.IsBlowUpSquare`: the hypothesis on `f`.

## Main results

* `FurtherNotions.WeightFiltration.IsBlowUpSquare.isExactBelow_pushOut`
-/

open AlgebraicTopology FurtherTheory Module Module.Grassmannian RealAlgebraic Set Topology

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

/-- A subset that is open and closed is cofibred. -/
theorem cofibred_of_isClopen {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClopen A) :
    Cofibred A := by
  classical
  refine ⟨⟨fun x => if x ∈ A then 0 else 1, continuous_const.if ?_ continuous_const⟩,
    ⟨Prod.fst, continuous_fst⟩, fun _ => rfl, fun _ _ _ => rfl, fun x => ?_, fun x t h => ?_⟩
  · exact fun x hx => (hA.frontier_eq.subset hx).elim
  · by_cases h : x ∈ A <;> simp [h]
  · by_contra hx
    have h : (if x ∈ A then (0 : unitInterval) else 1) < t := h
    exact (h.trans_le unitInterval.le_one').ne (if_neg hx)

variable {T T' B B' : Type} [TopologicalSpace T] [TopologicalSpace T'] [TopologicalSpace B]
  [TopologicalSpace B'] {m : ℕ}

namespace RegularSpace

/-- A regular space is compact. -/
theorem compactSpace (𝓡 : RegularSpace T) : CompactSpace T := by
  obtain ⟨n, P, hP, ⟨e⟩⟩ := 𝓡.exists_homeomorph
  have := isCompact_iff_compactSpace.1 hP
  exact e.symm.compactSpace

/-- A regular space is a Hausdorff space. -/
theorem t2Space (𝓡 : RegularSpace T) : T2Space T := by
  obtain ⟨n, P, hP, ⟨e⟩⟩ := 𝓡.exists_homeomorph
  exact e.isEmbedding.t2Space

/-- Closed subvarieties are cofibred. -/
theorem cofibred_range (𝓡 : RegularSpace T) (𝓑 : RegularSpace B) {i : C(B, T)}
    (hi : Function.Injective i) : Cofibred (range i) := by
  obtain ⟨n, P, hP, ⟨e⟩⟩ := 𝓡.exists_homeomorph
  obtain ⟨l, Q, hQ, ⟨d⟩⟩ := 𝓑.exists_homeomorph
  have := 𝓑.compactSpace
  have hj : IsClosedEmbedding fun x => (e (i x)).1 :=
    Continuous.isClosedEmbedding (by fun_prop) fun x y h => hi (e.injective (Subtype.ext h))
  have h := cofibred_of_isNbhdRetract hP hj.isClosed_range (by rintro _ ⟨x, rfl⟩; exact (e _).2)
    (isNbhdRetract_zeroSet P) (isNbhdRetract_of_homeomorph (isNbhdRetract_zeroSet Q)
      hj.isClosed_range (hj.isEmbedding.toHomeomorph.symm.trans d))
  convert h.preimage_homeomorph e
  ext z
  exact exists_congr fun x => ⟨fun h => congrArg (fun z => (e z).1) h, fun h =>
    e.injective (Subtype.ext h)⟩

end RegularSpace

section Incl

variable {Q : SmoothTruncation pointPair m} (E : Extension Q) (κ : (levelSpace Q).Augmentation B)
  (σ : (levelSpace E.total).Augmentation T) (i : C(B, T))

/-- The maps of the augmented levels of `Q` to those of an extension. -/
def inclLevelMap (p : ℕ) : C(κ.level p, σ.level p) :=
  σ.levelMap κ i E.incl.levelSpaceHom.toFun p

variable {i}

/-- The maps of the augmented levels of `Q` to those of an extension are embeddings if `i` is. -/
theorem isEmbedding_inclLevelMap (hi : IsEmbedding i) (p : ℕ) :
    IsEmbedding (inclLevelMap E κ σ i p) :=
  TruncatedSpace.Augmentation.isEmbedding_levelMap hi
    (fun _ _ => (sumHomeo _ _).isEmbedding.comp .inr) p

variable {E κ σ}

/-- The points of a level of the extension that come from `Q` are those of the second summand. -/
theorem mem_range_inclLevelMap_succ {p : ℕ} {hp : PLift (p < m)}
    {x : (sum (E.obj p hp.down) (Q.obj ⟨p, hp.down⟩)).points} :
    (⟨hp, x⟩ : σ.level (p + 1)) ∈ range (inclLevelMap E κ σ i (p + 1)) ↔
      ∃ y, sumInr _ _ y = x := by
  constructor
  · rintro ⟨⟨hp', y⟩, hy⟩
    obtain rfl : hp' = hp := Subsingleton.elim _ _
    exact ⟨y, eq_of_heq (Sigma.mk.inj hy).2⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨hp, y⟩, rfl⟩

/-- The points of a level of the extension that do not come from `Q` are those of the first summand.
-/
theorem exists_sumInl_eq {p : ℕ} {hp : PLift (p < m)}
    {x : (sum (E.obj p hp.down) (Q.obj ⟨p, hp.down⟩)).points}
    (hx : (⟨hp, x⟩ : σ.level (p + 1)) ∉ range (inclLevelMap E κ σ i (p + 1))) :
    ∃ y, sumInl _ _ y = x :=
  (sum_cases x).resolve_right fun h => hx (mem_range_inclLevelMap_succ.2 h)

/-- The levels of `Q` are cofibred in those of an extension if the range of `i` is. -/
theorem cofibred_range_inclLevelMap (hi : Cofibred (range i)) (p : ℕ) :
    Cofibred (range (inclLevelMap E κ σ i p)) := by
  rcases p with _ | p
  · exact hi
  · have key (hp : PLift (p < m)) :
        IsClopen (Sigma.mk hp ⁻¹' range (inclLevelMap E κ σ i (p + 1))) := by
      have h : Sigma.mk hp ⁻¹' range (inclLevelMap E κ σ i (p + 1)) =
          (sumHomeo (E.obj p hp.down) (Q.obj ⟨p, hp.down⟩)).symm ⁻¹' range Sum.inr :=
        Set.ext fun x => mem_range_inclLevelMap_succ.trans
          ⟨fun ⟨y, hy⟩ => ⟨y, by simp [← hy, sumInr]⟩, fun ⟨y, hy⟩ =>
            ⟨y, (congrArg (sumHomeo _ _) hy).trans ((sumHomeo _ _).apply_symm_apply x)⟩⟩
      rw [h]
      exact isClopen_range_inr.preimage (sumHomeo _ _).symm.continuous
    exact cofibred_of_isClopen
      ⟨isClosed_sigma_iff.2 fun hp => (key hp).1, isOpen_sigma_iff.2 fun hp => (key hp).2⟩

end Incl

/-- A square of regular maps of regular spaces with embeddings `i : B → T` and `i' : B' → T'`, in
which `f : T' → T` is bijective outside `B` and `B'`. -/
structure IsBlowUpSquare (𝓡 : RegularSpace T) (𝓡' : RegularSpace T') (𝓑 : RegularSpace B)
    (𝓑' : RegularSpace B') (f : C(T', T)) (g : C(B', B)) (i : C(B, T)) (i' : C(B', T')) : Prop where
  isRegular_f : ∀ {S : SmoothProjectiveVariety} {ε : S.points → T'}, 𝓡'.IsRegular ε →
    𝓡.IsRegular fun x => f (ε x)
  isRegular_g : ∀ {S : SmoothProjectiveVariety} {ε : S.points → B'}, 𝓑'.IsRegular ε →
    𝓑.IsRegular fun x => g (ε x)
  isRegular_i : ∀ {S : SmoothProjectiveVariety} {ε : S.points → B}, 𝓑.IsRegular ε →
    𝓡.IsRegular fun x => i (ε x)
  isRegular_i' : ∀ {S : SmoothProjectiveVariety} {ε : S.points → B'}, 𝓑'.IsRegular ε →
    𝓡'.IsRegular fun x => i' (ε x)
  injective_i : Function.Injective i
  injective_i' : Function.Injective i'
  comm : ∀ x, f (i' x) = i (g x)
  preimage : f ⁻¹' range i = range i'
  bijOn : BijOn f (range i')ᶜ (range i)ᶜ

namespace IsBlowUpSquare

variable {𝓡 : RegularSpace T} {𝓡' : RegularSpace T'} {𝓑 : RegularSpace B} {𝓑' : RegularSpace B'}
  {f : C(T', T)} {g : C(B', B)} {i : C(B, T)} {i' : C(B', T')}
  (h : IsBlowUpSquare 𝓡 𝓡' 𝓑 𝓑' f g i i')
  {R Q : SmoothTruncation pointPair m} {ψ : TruncationHom le_rfl R Q} {P : Extension R}
  {ρ : (levelSpace R).Augmentation B'} {κ : (levelSpace Q).Augmentation B}
  {π : (levelSpace P.total).Augmentation T'} {σ : (levelSpace (P.map ψ).total).Augmentation T}

variable (ψ P π σ f) in
/-- The maps of the augmented levels of `P` to those of the push-out. -/
def pushOutLevelMap (p : ℕ) : C(π.level p, σ.level p) :=
  σ.levelMap π f (P.mapHom ψ).levelSpaceHom.toFun p

include h in
/-- The points of the levels of `P` that are sent to points of `Q` are those that come from `R`. -/
theorem preimage_pushOutLevelMap (p : ℕ) :
    pushOutLevelMap f ψ P π σ p ⁻¹' range (inclLevelMap (P.map ψ) κ σ i p) =
      range (inclLevelMap P ρ π i' p) := by
  rcases p with _ | p
  · exact h.preimage
  ext ⟨hp, x⟩
  refine (mem_range_inclLevelMap_succ (E := P.map ψ)).trans
    (Iff.trans ?_ mem_range_inclLevelMap_succ.symm)
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := sum_cases x
  · refine iff_of_false ?_ fun ⟨y, hy⟩ => sumInr_ne_sumInl hy
    rintro ⟨y, hy⟩
    exact sumInr_ne_sumInl (hy.trans (P.totalMap_inl ψ p hp.down x))
  · exact iff_of_true ⟨_, (P.totalMap_inr ψ p hp.down x).symm⟩ ⟨x, rfl⟩

include h in
/-- The maps to the levels of the push-out are bijective outside the levels of `R` and `Q`. -/
theorem bijOn_pushOutLevelMap (p : ℕ) : BijOn (pushOutLevelMap f ψ P π σ p)
    (range (inclLevelMap P ρ π i' p))ᶜ (range (inclLevelMap (P.map ψ) κ σ i p))ᶜ := by
  rcases p with _ | p
  · exact h.bijOn
  have key (hp : PLift (p < m)) (y) : pushOutLevelMap f ψ P π σ (p + 1) ⟨hp, sumInl _ _ y⟩ =
      (⟨hp, sumInl _ _ y⟩ : σ.level (p + 1)) :=
    congrArg (Sigma.mk hp) (P.totalMap_inl ψ p hp.down y)
  refine ⟨fun x hx hx' => hx ?_, ?_, ?_⟩
  · rw [← h.preimage_pushOutLevelMap (κ := κ) (σ := σ)]
    exact hx'
  · rintro ⟨hp, x⟩ hx ⟨hp', x'⟩ hx' hxx'
    obtain rfl : hp = hp' := Subsingleton.elim _ _
    obtain ⟨x, rfl⟩ := exists_sumInl_eq hx
    obtain ⟨x', rfl⟩ := exists_sumInl_eq hx'
    have hxx' := (key hp x).symm.trans (hxx'.trans (key hp x'))
    obtain rfl : x = x' := sumInl_injective (eq_of_heq (Sigma.mk.inj hxx').2)
    rfl
  · rintro ⟨hp, x⟩ hx
    obtain ⟨x, rfl⟩ := exists_sumInl_eq hx
    exact ⟨⟨hp, sumInl _ _ x⟩, mem_range_inclLevelMap_succ.not.2
      fun ⟨y, hy⟩ => sumInr_ne_sumInl hy, key hp x⟩

include h in
/-- The push-out is a semi-simplicial variety over `T`. -/
theorem exists_augmentation (hκ : ∀ h, 𝓑.IsRegular (κ.toFun h))
    (hπ : ∀ h, 𝓡'.IsRegular (π.toFun h)) (hψ : ∀ h x, κ.toFun h (ψ.toFun 0 h x) = g (ρ.toFun h x))
    (hP : ∀ h x, π.toFun h (sumInr _ _ x) = i' (ρ.toFun h x)) :
    ∃ σ : (levelSpace (P.map ψ).total).Augmentation T, (∀ h, 𝓡.IsRegular (σ.toFun h)) ∧
      (∀ h x, σ.toFun h (sumInr _ _ x) = i (κ.toFun h x)) ∧
        ∀ h x, σ.toFun h (P.totalMap ψ 0 h x) = f (π.toFun h x) := by
  let σ₀ (h0 : 0 < m) := sumElim (fun x => f (π.toFun h0 (sumInl (P.obj 0 h0) (R.obj ⟨0, h0⟩) x)))
    fun y => i (κ.toFun h0 y)
  have hσ₀ h0 : 𝓡.IsRegular (σ₀ h0) := 𝓡.isRegular_sumElim
    (h.isRegular_f (𝓡'.comp (hπ h0) (isRegularPairMap_sumHomeo_inl _ _))) (h.isRegular_i (hκ h0))
  have hσ h0 x : σ₀ h0 (P.totalMap ψ 0 h0 x) = f (π.toFun h0 x) := by
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := sum_cases x
    · exact (congrArg _ (P.totalMap_inl ψ 0 h0 x)).trans (sumElim_inl _ _ x)
    · refine (congrArg _ (P.totalMap_inr ψ 0 h0 x)).trans ((sumElim_inr _ _ _).trans ?_)
      rw [hψ, ← h.comm]
      exact congrArg f (hP h0 x).symm
  refine ⟨⟨fun h0 => ⟨σ₀ h0, 𝓡.continuous (hσ₀ h0)⟩, fun h0 x => ?_⟩, hσ₀,
    fun h0 x => sumElim_inr _ _ x, hσ⟩
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := sum_cases x
  · have key j : σ₀ (Nat.lt_of_succ_lt h0) ((P.map ψ).totalFace 0 h0 j (sumInl _ _ x)) =
        f (π.toFun (Nat.lt_of_succ_lt h0) (P.totalFace 0 h0 j (sumInl _ _ x))) :=
      (congrArg _ (sumElim_inl _ _ x)).trans
        ((hσ _ _).trans (congrArg (fun y => f (π.toFun _ y)) (sumElim_inl _ _ x).symm))
    exact (key 0).trans ((congrArg f (π.toFun_face h0 _)).trans (key 1).symm)
  · have key j : σ₀ (Nat.lt_of_succ_lt h0) ((P.map ψ).totalFace 0 h0 j (sumInr _ _ x)) =
        i (κ.toFun (Nat.lt_of_succ_lt h0) (Q.face 0 h0 j x)) :=
      (congrArg _ (sumElim_inr _ _ x)).trans (sumElim_inr _ _ _)
    exact (key 0).trans ((congrArg i (κ.toFun_face h0 x)).trans (key 1).symm)

include h in
/-- The cochains of the levels of a push-out of hypercoverings are exact. -/
theorem isExactBelow_pushOut (k A : Type) [CommRing k] [AddCommGroup A] [Module k A]
    (hρ : ρ.IsHypercovering) (hκ : κ.IsHypercovering) (hπ : π.IsHypercovering)
    (hψ : ∀ h x, κ.toFun h (ψ.toFun 0 h x) = g (ρ.toFun h x))
    (hP : ∀ h x, π.toFun h (sumInr _ _ x) = i' (ρ.toFun h x))
    (hQ : ∀ h x, σ.toFun h (sumInr _ _ x) = i (κ.toFun h x))
    (hσ : ∀ h x, σ.toFun h (P.totalMap ψ 0 h x) = f (π.toFun h x)) :
    (augmentedCochains σ.face_face k A).IsExactBelow m := by
  have := 𝓑.compactSpace
  have := 𝓑'.compactSpace
  have := 𝓡.t2Space
  have := 𝓡'.t2Space
  have hfi : ∀ p x, pushOutLevelMap f ψ P π σ p (inclLevelMap P ρ π i' p x) =
      inclLevelMap (P.map ψ) κ σ i p (κ.levelMap ρ g ψ.levelSpaceHom.toFun p x) := by
    rintro (_ | p) x
    · exact h.comm x
    · exact congrArg (Sigma.mk x.1) (P.totalMap_inr ψ p x.1.down x.2)
  refine isExactBelow_augmentedCochains σ.face_face π.face_face κ.face_face ρ.face_face
    (f := pushOutLevelMap f ψ P π σ) (g := κ.levelMap ρ g ψ.levelSpaceHom.toFun)
    (i := inclLevelMap (P.map ψ) κ σ i) (i' := inclLevelMap P ρ π i')
    (TruncatedSpace.Augmentation.levelMap_face
      (fun p hp i x => ((P.mapHom ψ).face_toFun p hp i x).symm) fun h x => (hσ h x).symm)
    (TruncatedSpace.Augmentation.levelMap_face (fun p hp i x => (ψ.face_toFun p hp i x).symm)
      fun h x => (hψ h x).symm)
    (TruncatedSpace.Augmentation.levelMap_face
      (fun p hp i x => ((P.map ψ).incl.face_toFun p hp i x).symm) fun h x => (hQ h x).symm)
    (TruncatedSpace.Augmentation.levelMap_face
      (fun p hp i x => (P.incl.face_toFun p hp i x).symm) fun h x => (hP h x).symm)
    (isEmbedding_inclLevelMap _ _ _ (i.continuous.isClosedEmbedding h.injective_i).isEmbedding)
    (isEmbedding_inclLevelMap _ _ _ (i'.continuous.isClosedEmbedding h.injective_i').isEmbedding)
    hfi ?_ ?_ (𝓑.isExactBelow hκ k A) (𝓡'.isExactBelow hπ k A) (𝓑'.isExactBelow hρ k A)
  · rintro p _ ⟨x, rfl⟩
    exact ⟨_, (hfi p x).symm⟩
  · intro p n
    obtain ⟨l, K, hK, ⟨e⟩⟩ := 𝓡.exists_homeomorph_level σ p
    have := e.isEmbedding.t2Space
    obtain ⟨l', K', hK', ⟨e'⟩⟩ := 𝓡'.exists_homeomorph_level π p
    have := isCompact_iff_compactSpace.1 hK'
    have := e'.symm.compactSpace
    exact relativeCohomology_map_bijective k A _
      (cofibred_range_inclLevelMap (𝓡.cofibred_range 𝓑 h.injective_i) p).isClosed
      (cofibred_range_inclLevelMap (𝓡'.cofibred_range 𝓑' h.injective_i') p)
      (h.preimage_pushOutLevelMap p) (h.bijOn_pushOutLevelMap p) n _

end IsBlowUpSquare

end FurtherNotions.WeightFiltration
