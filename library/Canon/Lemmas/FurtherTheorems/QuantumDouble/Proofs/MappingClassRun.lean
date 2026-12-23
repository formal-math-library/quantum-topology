import Canon.FockGoncharov.DonaldsonThomas.Proofs.BirationalRun
import Canon.FockGoncharov.DonaldsonThomas.Proofs.GeometricRun
import Canon.FockGoncharov.DonaldsonThomas.Proofs.TriangulationRun
import Canon.Lemmas.GarsideBaxter.GroupImage.Isotopy
import Canon.Lemmas.FurtherTheorems.QuantumDouble.Proofs.QuantumAction
import Canon.Lemmas.FurtherTheorems.QuantumDouble.Proofs.RunAgreement
import Canon.Lemmas.FurtherTheorems.QuantumDouble.SmoothOrientation

/-!
# Mapping classes as composites of mutations

A diffeomorphism carries an ideal triangulation to another one, and a sequence of flips leads back.
So it acts on the framed local systems by a run of mutations that returns to the feed of the
triangulation.  The runs multiply at the points with positive coordinates, and composites of
mutations that agree there agree on the quantum spaces.

## Main definitions and results

* `FurtherTheorems.QuantumDouble.IsRunOf`: the run of a diffeomorphism, with
  `FurtherTheorems.QuantumDouble.exists_isRunOf` and `FurtherTheorems.QuantumDouble.IsRunOf.mul`.
* `FurtherTheorems.QuantumDouble.exists_mappingClass_aut`: the action on the quantum spaces.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.QuantumDouble

open Cluster FockGoncharov GarsideBaxter GarsideBaxter.DonaldsonThomas QuantumModularAction Surface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] {o : Manifold.Orientation (𝓡∂ 2) M} {P : Finset M}

/-- A diffeomorphism of a marked surface preserves the marked points. -/
theorem mem_iff_of_mem_markedDiffeoGroup {h : M ≃ₜ M} (hh : h ∈ markedDiffeoGroup o (P : Set M))
    (x : M) : h x ∈ P ↔ x ∈ P := by
  have h1 : h '' (P : Set M) = P := hh.2
  constructor
  · intro hx
    have h2 : h x ∈ h '' (P : Set M) := by rwa [h1]
    exact (h.injective.mem_set_image).1 h2
  · intro hx
    have h2 : h x ∈ h '' (P : Set M) := ⟨x, hx, rfl⟩
    rwa [h1] at h2

/-- The transports by diffeomorphisms of one mapping class are isomorphic. -/
theorem isIsomorphic_pushforward_of_mk_eq [T1Space M] {K : Type*} [Field K] {m : ℕ}
    (L : FramedLocalSystem K m P) {h h' : markedDiffeoGroup o (P : Set M)}
    (hh : ∀ x, (h : M ≃ₜ M) x ∈ P ↔ x ∈ P) (hh' : ∀ x, (h' : M ≃ₜ M) x ∈ P ↔ x ∈ P)
    (e : (QuotientGroup.mk h : MarkedMod o (P : Set M)) = QuotientGroup.mk h') :
    (L.pushforward h hh).IsIsomorphic (L.pushforward h' hh') := by
  obtain ⟨F, hF, hs, h0, h1⟩ := MarkedMod.mk_eq_mk_iff.1 e
  have h2 := isIsomorphic_pushforward_of_isotopy (fun t => F t)
    (hs.continuous.comp (continuous_subtype_val.prodMap continuous_id))
    (fun t => mem_iff_of_mem_markedDiffeoGroup (hF t)) L
  simpa only [Set.Icc.coe_zero, Set.Icc.coe_one, h0, h1] using h2

variable {F E : Type} [Fintype F] {T : IdealTriangulation ↥((P : Set M)ᶜ) F E} {m : ℕ}

variable (T m) in
/-- In the coordinates of `T` the diffeomorphism `h` acts on the framed local systems by the
mutations of the list `ks` and the relabelling `π`. -/
def IsRunOf (h : markedDiffeoGroup o (P : Set M)) (ks : List (InnerVertex T.side m))
    (π : Equiv.Perm (InnerVertex T.side m)) : Prop :=
  HoldsGenerically fun K _ _ x =>
    ImageAt T T (SystemRel.pushforward m h (mem_iff_of_mem_markedDiffeoGroup h.2)) K x
      fun a => xMutationRun (mTriangulationExchange T m) ks x (π a)

/-- Every diffeomorphism acts by a run of mutations that returns to the feed. -/
theorem exists_isRunOf {g b : ℕ} (hM : IsOfType M g b 0) (hm : 2 ≤ m)
    (hT : ∀ f, Function.Injective (T.side f)) (h : markedDiffeoGroup o (P : Set M)) :
    ∃ ks π, (∀ i j, ks.foldl (matrixMutation id) (mTriangulationExchange T m) (π i) (π j) =
      mTriangulationExchange T m i j) ∧ IsRunOf T m h ks π := by
  have := hM.compactSpace
  have := hM.t2Space
  obtain ⟨o', ho'⟩ := exists_orientation_preservesOn o
  obtain ⟨ks, π, hseed, hrun⟩ := isTrackedRun_pushforward_of_preservesOn hM hm T hT h
    (mem_iff_of_mem_markedDiffeoGroup h.2) (ho' h h.2.1)
  exact ⟨ks, π, hseed.exchange, hrun⟩

/-- The run of a diffeomorphism gives the images under its mapping class. -/
theorem IsRunOf.imageAt [CompactSpace M] [T2Space M] (hm : 0 < m)
    {h : markedDiffeoGroup o (P : Set M)} {ks : List (InnerVertex T.side m)}
    {π : Equiv.Perm (InnerVertex T.side m)} (H : IsRunOf T m h ks π) :
    HoldsGenerically fun K _ _ x =>
      ImageAt T T (fun _ _ => IsMappingClassImage (QuotientGroup.mk h)) K x
        fun a => xMutationRun (mTriangulationExchange T m) ks x (π a) := by
  have hh := mem_iff_of_mem_markedDiffeoGroup h.2
  refine H.mono fun K _ _ x _ hx L hL =>
    ⟨⟨_, h, hh, rfl, isIsomorphic_pushforward_of_mk_eq L hh hh rfl⟩, ?_⟩
  rintro L' ⟨h', hh', e, hL'⟩
  exact hasInnerCoordinates_of_isIsomorphic hm (hasInnerCoordinates_of_isIsomorphic hm
    ((hx L hL).2 _ rfl) (isIsomorphic_pushforward_of_mk_eq L hh hh' e.symm)) hL'

/-- **The runs of diffeomorphisms multiply** as their mapping classes. -/
theorem IsRunOf.mul [CompactSpace M] [T2Space M] (hm : 0 < m)
    {h h' h'' : markedDiffeoGroup o (P : Set M)}
    {ks ks' ks'' : List (InnerVertex T.side m)} {π π' π'' : Equiv.Perm (InnerVertex T.side m)}
    (H : IsRunOf T m h ks π) (H' : IsRunOf T m h' ks' π') (H'' : IsRunOf T m h'' ks'' π'')
    (e : (QuotientGroup.mk h'' : MarkedMod o (P : Set M)) =
      QuotientGroup.mk h * QuotientGroup.mk h') {z : InnerVertex T.side m → ℝ}
    (hz : ∀ i, 0 < z i) :
    xMutationRun (mTriangulationExchange T m) ks'' z ∘ π'' =
      xMutationRun (mTriangulationExchange T m) ks
        (xMutationRun (mTriangulationExchange T m) ks' z ∘ π') ∘ π := by
  funext a
  refine eq_of_holdsGenerically
    (f := fun K _ _ z => xMutationRun (mTriangulationExchange T m) ks'' z (π'' a))
    (g := fun K _ _ z => xMutationRun (mTriangulationExchange T m) ks
      (fun i => xMutationRun (mTriangulationExchange T m) ks' z (π' i)) (π a))
    (isPositiveRational_run ks'' _ (fun i _ _ _ x => x i) IsPositiveRational.coord (π'' a))
    (isPositiveRational_run ks _
      (fun i _ _ _ x => xMutationRun (mTriangulationExchange T m) ks' x (π' i))
      (fun i => isPositiveRational_run ks' _ (fun i _ _ _ x => x i) IsPositiveRational.coord (π' i))
      (π a)) ((HoldsGenerically.and H'' (HoldsGenerically.and H'
        (HoldsGenerically.comp_run H
          (mTriangulationExchange T m) ks' π'))).mono fun K _ _ x hx hxx => ?_) hz
  obtain ⟨L, hL⟩ := exists_hasInnerCoordinates (T := T) (P := P) (by omega) hx
  have h1 := (hxx.1 L hL).2 _ rfl
  have h2 := (hxx.2.1 L hL).2 _ rfl
  have h3 := (hxx.2.2.2 _ h2).2 _ rfl
  rw [pushforward_trans_eq] at h3
  exact congrFun (eq_of_hasInnerCoordinates (hasInnerCoordinates_of_isIsomorphic hm h1
    (isIsomorphic_pushforward_of_mk_eq (h := h'') (h' := h * h') L _ _ e)) h3) a

variable (T m) in
/-- In the coordinates of `T` the mapping class `φ` acts on the moduli space by the mutations of the
list `ks` and the relabelling `π`. -/
abbrev ActsBy (φ : MarkedMod o (P : Set M)) (ks : List (InnerVertex T.side m))
    (π : Equiv.Perm (InnerVertex T.side m)) : Prop :=
  IsBirationallyEqual (Obj := fun K _ => FramedLocalSystem K m P)
    (fun _ _ => FramedLocalSystem.IsIsomorphic) (fun _ _ => HasInnerCoordinates T)
    (fun _ _ => IsMappingClassImage φ)
    fun _ _ x v => xMutationRun (mTriangulationExchange T m) ks x (π v)

/-- **The mapping classes act on the quantum spaces** by the composites of quantum mutations in the
directions in which they act on the moduli space. -/
theorem exists_mappingClass_aut {g b : ℕ} (hM : IsOfType M g b 0) (hm : 2 ≤ m)
    (hT : ∀ f, Function.Injective (T.side f)) :
    ∃ ρ : MarkedMod o (P : Set M) ⟶ GrpCat.of (QuantumAut (triangulationFeed T m)),
      ∀ φ, (∃ ks π, ActsBy T m φ ks π) ∧
        ∀ ks π, ActsBy T m φ ks π →
          IsClusterTransformationMap (triangulationFeed T m) ks π (ρ φ) := by
  have := hM.compactSpace
  have := hM.t2Space
  choose h hh using fun φ : MarkedMod o (P : Set M) => QuotientGroup.mk_surjective φ
  choose ks π hε H using fun φ => exists_isRunOf (o := o) hM hm hT (h φ)
  obtain ⟨ρ, hρ⟩ := exists_quantumAction_feed (f := triangulationFeed T m)
    (fun _ => rfl) ks π hε fun φ ψ z hz =>
      (H φ).mul (by omega) (H ψ) (H (φ * ψ)) (by rw [hh, hh, hh]) hz
  refine ⟨GrpCat.ofHom ρ, fun φ => ⟨⟨ks φ, π φ, ?_⟩, fun ls σ hls => hρ φ ls σ fun z hz => ?_⟩⟩
  · have h1 := isBirationallyEqual_of_imageAt (by omega)
      (isBirationalSelfMap_run (mTriangulationExchange T m) (ks φ) (π φ)) ((H φ).imageAt (by omega))
    rwa [hh] at h1
  · obtain ⟨-, q, hq, h1⟩ := hls
    funext a
    have hP := mem_iff_of_mem_markedDiffeoGroup (h φ).2
    refine xMutationRun_eq_of_imageAt (Φ := SystemRel.pushforward m (h φ) hP)
      (by omega) ⟨q, hq, fun K _ _ x hx hqx L hL => ⟨⟨_, rfl⟩, fun L' hL' => ?_⟩⟩ (H φ)
      (fun K _ L L' L'' hL' hL'' => ?_) hz a
    · exact ((h1 K x hx hqx).2.2 L hL).2.1 L'
        ⟨h φ, hP, hh φ, hL' ▸ isIsomorphic_pushforward_of_mk_eq L hP hP rfl⟩
    · rw [hL', hL'']
      exact isIsomorphic_pushforward_of_mk_eq L hP hP rfl

end FurtherTheorems.QuantumDouble
