/-
Closed curves and their brackets under maps of oriented surfaces.
-/
import Canon.Lemmas.Goldman.Loops.FreeClass
import Canon.Lemmas.Goldman.Loops.Velocity
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.SignDet
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Goldman's bracket and maps of surfaces

An injective smooth map of oriented surfaces that preserves orientation carries generic pairs to
generic pairs, keeps the signs of their crossings and carries the products of the loops at the
crossings to those of the images.  So it carries Goldman's bracket to Goldman's bracket.  The two
surfaces may have different models, for example an open set of interior points and the surface.

* `Goldman.FreeLoopClass.map`: the map of free homotopy classes of a continuous map.
* `Goldman.isGenericPair_comp_iff`, `Goldman.loopBracket_comp`.
-/

open Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

/-- A continuous map acts on free homotopy classes of loops. -/
def FreeLoopClass.map {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] (f : C(S, T)) :
    FreeLoopClass S → FreeLoopClass T :=
  Quotient.map f.comp fun _ _ h => (ContinuousMap.Homotopic.refl f).comp h

/-- The class of the image of a loop. -/
theorem FreeLoopClass.map_mk {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] (f : C(S, T))
    (c : C(Circle, S)) : FreeLoopClass.map f (.mk c) = .mk (f.comp c) := rfl

/-- Homotopic maps act in the same way. -/
theorem FreeLoopClass.map_eq_of_homotopic {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    {f g : C(S, T)} (h : f.Homotopic g) : FreeLoopClass.map f = FreeLoopClass.map g := by
  funext x
  induction x using Quotient.ind with
  | _ c => exact Quotient.sound (h.comp (ContinuousMap.Homotopic.refl c))

/-- A map that is homotopic to the identity acts trivially. -/
theorem FreeLoopClass.map_eq_id {S : Type*} [TopologicalSpace S] {f : C(S, S)}
    (h : f.Homotopic (ContinuousMap.id S)) : FreeLoopClass.map f = id := by
  rw [FreeLoopClass.map_eq_of_homotopic h]
  funext x
  induction x using Quotient.ind with
  | _ c => rfl

/-- A linear map that carries one orientation of the plane to another keeps the sign of a pair
of vectors. -/
theorem sign_someVector_map
    {w w' : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hL : Manifold.CarriesOrientation w w' L) (u v : EuclideanSpace ℝ (Fin 2)) :
    ((SignType.sign ((Module.Ray.someVector w') fun i =>
        ![L u, L v] (Fin.cast finrank_euclideanSpace_fin i)) : SignType) : ℤ) =
      (SignType.sign ((Module.Ray.someVector w) fun i =>
        ![u, v] (Fin.cast finrank_euclideanSpace_fin i)) : SignType) := by
  classical
  let eR : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := (Manifold.Orientation.euclidean 2).toFun 0
  have h := (Manifold.carriesOrientation_iff_sign_det (E := EuclideanSpace ℝ (Fin 2))
    eR w w' L).1 hL
  rw [sign_someVector_apply, sign_someVector_apply, planeDet_map, sign_mul, SignType.coe_mul]
  generalize SignType.sign
    (LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) = σ at h ⊢
  split_ifs at h ⊢ <;> cases σ <;> simp_all

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {H' : Type*} [TopologicalSpace H'] {J' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'}
  {T : Type*} [TopologicalSpace T] [ChartedSpace H' T]

/-- The velocity of the image of a curve is the image of its velocity. -/
theorem circleVelocity_comp (f : C^∞⟮J, S; J', T⟯) (α : C^∞⟮𝓡 1, Circle; J, S⟯) (s : Circle) :
    circleVelocity (f.comp α) s =
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from mfderiv J J' f (α s))
        (circleVelocity α s) := by
  have hα : MDifferentiableAt 𝓘(ℝ) J (fun u : ℝ => α (s * Circle.exp u)) 0 :=
    (α.contMDiff.comp (contMDiff_const.mul contMDiff_circleExp)).mdifferentiableAt (by simp)
  have e : α (s * Circle.exp 0) = α s := by rw [Circle.exp_zero, mul_one]
  unfold circleVelocity
  refine Eq.trans ?_ (mfderiv_comp_apply_of_eq (x := (0 : ℝ)) (f := fun u : ℝ => α (s * Circle.exp u))
    (g := f) (f.contMDiff.mdifferentiableAt (by simp)) hα e (1 : ℝ))
  rfl

/-- The loop of the image of a curve is the image of its loop. -/
theorem loopFrom_comp (f : C^∞⟮J, S; J', T⟯) (α : C^∞⟮𝓡 1, Circle; J, S⟯) (s : Circle) :
    loopFrom (f.comp α) s = (loopFrom α s).map f.contMDiff.continuous :=
  Path.ext rfl

omit [ChartedSpace H S] [ChartedSpace H' T] in
/-- The map of the circle of the image of a loop. -/
theorem circleMapOfLoop_map (f : C(S, T)) {p : S} (L : Path p p) :
    circleMapOfLoop (L.map f.continuous) = f.comp (circleMapOfLoop L) := by
  ext z
  obtain ⟨t, rfl⟩ : ∃ t : unitInterval, Circle.exp (2 * Real.pi * t) = z := by
    obtain ⟨u, rfl⟩ : ∃ u, Circle.exp u = z := ⟨_, Circle.exp_arg z⟩
    refine ⟨⟨Int.fract (u / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    rw [Circle.exp_eq_exp]
    refine ⟨-⌊u / (2 * Real.pi)⌋, ?_⟩
    simp only [Int.fract]
    push_cast
    field_simp
    ring
  rw [ContinuousMap.comp_apply, circleMapOfLoop_exp, circleMapOfLoop_exp, Path.map_coe,
    Function.comp_apply]

/-- The product at a crossing of the images is the image of the product. -/
theorem productLoop_comp (f : C^∞⟮J, S; J', T⟯) (α β : C^∞⟮𝓡 1, Circle; J, S⟯) {s t : Circle}
    (h : α s = β t) (h' : f.comp α s = f.comp β t) :
    productLoop (f.comp α) (f.comp β) s t h' =
      (⟨f, f.contMDiff.continuous⟩ : C(S, T)).comp (productLoop α β s t h) := by
  unfold productLoop
  rw [← circleMapOfLoop_map, Path.map_trans, loopFrom_comp, loopFrom_comp]
  rfl

/-- An injective map with injective differentials carries generic pairs to generic pairs, and
only these. -/
theorem isGenericPair_comp_iff {f : C^∞⟮J, S; J', T⟯} (hf : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv J J' f x)) {α β : C^∞⟮𝓡 1, Circle; J, S⟯} :
    IsGenericPair (f.comp α) (f.comp β) ↔ IsGenericPair α β := by
  have hv : ∀ (γ : C^∞⟮𝓡 1, Circle; J, S⟯) (s : Circle),
      circleVelocity (f.comp γ) s = 0 ↔ circleVelocity γ s = 0 := fun γ s => by
    rw [circleVelocity_comp]
    exact map_eq_zero_iff _ (hd (γ s))
  have he : ∀ a : Circle ⊕ Circle,
      Sum.elim (f.comp α) (f.comp β) a = f (Sum.elim α β a) := by
    rintro (s | t) <;> rfl
  have hlin : ∀ a b : Circle ⊕ Circle, Sum.elim α β a = Sum.elim α β b →
      (LinearIndependent ℝ ![Sum.elim (circleVelocity (f.comp α)) (circleVelocity (f.comp β)) a,
          Sum.elim (circleVelocity (f.comp α)) (circleVelocity (f.comp β)) b] ↔
        LinearIndependent ℝ ![Sum.elim (circleVelocity α) (circleVelocity β) a,
          Sum.elim (circleVelocity α) (circleVelocity β) b]) := by
    intro a b hab
    have hD : ∀ c : Circle ⊕ Circle,
        Sum.elim (circleVelocity (f.comp α)) (circleVelocity (f.comp β)) c =
          (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
            mfderiv J J' f (Sum.elim α β c)) (Sum.elim (circleVelocity α) (circleVelocity β) c) := by
      rintro (s | t) <;> exact circleVelocity_comp f _ _
    rw [hD a, hD b, hab]
    set L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv J J' f (Sum.elim α β b)).toLinearMap with hL
    have e : ![L (Sum.elim (circleVelocity α) (circleVelocity β) a),
        L (Sum.elim (circleVelocity α) (circleVelocity β) b)] =
        L ∘ ![Sum.elim (circleVelocity α) (circleVelocity β) a,
          Sum.elim (circleVelocity α) (circleVelocity β) b] := by
      funext i
      fin_cases i <;> rfl
    change LinearIndependent ℝ ![L _, L _] ↔ _
    rw [e, L.linearIndependent_iff (LinearMap.ker_eq_bot.2 (hd _))]
  have hpre : ∀ p : S, Sum.elim (f.comp α) (f.comp β) ⁻¹' {f p} = Sum.elim α β ⁻¹' {p} := by
    intro p
    ext a
    simp [he, hf.eq_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun s hs => h1 s ((hv α s).2 hs), fun t ht => h2 t ((hv β t).2 ht),
      fun p => hpre p ▸ h3 (f p), fun a b hne hab => (hlin a b hab).1 (h4 a b hne ?_)⟩
    rw [he, he, hab]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun s hs => h1 s ((hv α s).1 hs), fun t ht => h2 t ((hv β t).1 ht), fun q => ?_,
      fun a b hne hab => ?_⟩
    · by_cases hq : ∃ p, f p = q
      · obtain ⟨p, rfl⟩ := hq
        exact hpre p ▸ h3 p
      · rw [show Sum.elim (f.comp α) (f.comp β) ⁻¹' {q} = ∅ from
          eq_empty_of_forall_notMem fun a ha => hq ⟨_, (he a).symm.trans ha⟩]
        simp
    · rw [he, he] at hab
      exact (hlin a b (hf hab)).2 (h4 a b hne (hf hab))

variable [IsManifold J ∞ S] [IsManifold J' ∞ T]

/-- A map that preserves orientation keeps the signs of the crossings. -/
theorem intersectionSign_comp (o : Manifold.Orientation J S) (o' : Manifold.Orientation J' T)
    (f : C^∞⟮J, S; J', T⟯) (α β : C^∞⟮𝓡 1, Circle; J, S⟯) {s t : Circle} (h : α s = β t)
    (hf : o.PreservesAt o' f (α s)) :
    intersectionSign o' (f.comp α) (f.comp β) s t = intersectionSign o α β s t := by
  unfold intersectionSign
  rw [circleVelocity_comp, circleVelocity_comp, ← h]
  exact sign_someVector_map
    (Manifold.Orientation.preservesAt_iff_carriesOrientation.1 hf) _ _

/-- **Maps of surfaces and the bracket.**  An injective map that preserves orientation carries
Goldman's bracket to the bracket of the images. -/
theorem loopBracket_comp (o : Manifold.Orientation J S) (o' : Manifold.Orientation J' T)
    (f : C^∞⟮J, S; J', T⟯) (hinj : Function.Injective f) (hf : ∀ x, o.PreservesAt o' f x)
    (α β : C^∞⟮𝓡 1, Circle; J, S⟯) :
    loopBracket o' (f.comp α) (f.comp β) =
      (loopBracket o α β).mapDomain (FreeLoopClass.map ⟨f, f.contMDiff.continuous⟩) := by
  let e : {st : Circle × Circle // α st.1 = β st.2} ≃
      {st : Circle × Circle // f.comp α st.1 = f.comp β st.2} :=
    Equiv.subtypeEquivRight fun st => (hinj.eq_iff (a := α st.1) (b := β st.2)).symm
  let G : {st : Circle × Circle // α st.1 = β st.2} → FreeLoopClass S →₀ ℤ := fun st =>
    Finsupp.single (FreeLoopClass.mk (productLoop α β st.1.1 st.1.2 st.2))
      (intersectionSign o α β st.1.1 st.1.2)
  let F : FreeLoopClass S → FreeLoopClass T :=
    FreeLoopClass.map ⟨f, f.contMDiff.continuous⟩
  have hterm : loopBracket o' (f.comp α) (f.comp β) = ∑ᶠ st, (G st).mapDomain F := by
    unfold loopBracket
    rw [← finsum_comp_equiv e]
    refine finsum_congr fun st => ?_
    rw [Finsupp.mapDomain_single, intersectionSign_comp o o' f α β (s := (e st).1.1)
      (t := (e st).1.2) st.2 (hf _)]
    refine congrArg (Finsupp.single · _) ?_
    exact congrArg FreeLoopClass.mk (productLoop_comp f α β st.2 (e st).2)
  rw [hterm]
  change _ = Finsupp.mapDomain F (∑ᶠ st, G st)
  by_cases hfin : G.support.Finite
  · exact (AddMonoidHom.map_finsum (Finsupp.mapDomain.addMonoidHom F) hfin).symm
  · rw [finsum_of_infinite_support hfin, Finsupp.mapDomain_zero]
    refine finsum_of_infinite_support fun h => hfin (h.subset fun st hst => ?_)
    simp only [Function.mem_support, ne_eq, G, Finsupp.single_eq_zero, Finsupp.mapDomain_single]
      at hst ⊢
    exact hst

end Goldman

end
