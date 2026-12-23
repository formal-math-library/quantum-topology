import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FurtherProofs.ClosedPositivity.EdgeValue
import Canon.Lemmas.FurtherProofs.ClosedPositivity.HolonomyClasses
import Canon.Lemmas.FurtherProofs.ClosedPositivity.PairMap

/-!
# The classes of the circles of the map of two systems of curves

Closed curves of a path connected space are freely homotopic exactly if their values in the
fundamental group are conjugate. So the circles of all smoothings of two transverse systems of
curves have classes with the rules of `CircleClasses`: the free homotopy classes without direction.

## Main results

* `loopHomotopic_iff_isConj`, `exists_loopHomotopic_const_iff`, `unorientedHomotopic_iff`: free
  homotopies of closed curves and their values;
* `CrossingMap.exists_circleClasses`: the classes of the circles.
-/

noncomputable section

namespace FurtherProofs.ClosedPositivity

open Surface Function FundamentalGroup StateCircles
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)
open scoped Manifold ContDiff

section Loops

open scoped unitInterval

variable {X : Type*} [TopologicalSpace X]

/-- A closed curve through `x` and one through `y` are freely homotopic if the first one is
homotopic to the second one with a tail from `x` to `y`. -/
theorem loopHomotopic_of_homotopic {f g : ℝ → X} {x y : X} (hf : Periodic f 1) (hg : Periodic g 1)
    {p : Path x x} {q : Path y y} (hp : ∀ t : I, p t = f t) (hq : ∀ t : I, q t = g t) (r : Path x y)
    (h : p.Homotopic (r.trans (q.trans r.symm))) : LoopHomotopic f g := by
  -- closed curves of period one are maps of the circle
  have key : ∀ {f : ℝ → X} {x : X} {p : Path x x}, Periodic f 1 → (∀ t : I, p t = f t) →
      ∃ c : C(Circle, X), (∀ t : I, c (Circle.exp (2 * Real.pi * t)) = p t) ∧
        ∀ t : ℝ, c (Circle.exp (2 * Real.pi * t)) = f t := by
    intro f x p hf hp
    obtain ⟨c, hc⟩ := exists_circleMap p
    refine ⟨c, hc, fun t => ?_⟩
    have h1 : f t = f (Int.fract t) := by
      conv_lhs => rw [← Int.fract_add_floor t]
      simpa using hf.int_mul ⌊t⌋ (Int.fract t)
    have h2 : Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * Int.fract t) := by
      rw [Circle.exp_eq_exp]
      exact ⟨⌊t⌋, by rw [Int.fract]; ring⟩
    rw [h1, h2]
    exact (hc ⟨_, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).trans (hp _)
  obtain ⟨c, hc, hcf⟩ := key hf hp
  obtain ⟨d, hd, hdg⟩ := key hg hq
  obtain ⟨l, hl⟩ := exists_circleMap (r.trans (q.trans r.symm))
  obtain ⟨H⟩ := (homotopic_of_path_homotopic h hc hl).trans (homotopic_of_conj r q hl hd)
  refine ⟨fun z => H (Set.projIcc 0 1 zero_le_one z.1, Circle.exp (2 * Real.pi * z.2)),
    by fun_prop, fun t => by simp [hcf], fun t => by simp [hdg], fun u t => ?_⟩
  simp only [mul_add, mul_one, Circle.exp_add_two_pi]

variable [PathConnectedSpace X] {x₀ : X} {Φ : ∀ {a b : X}, Quotient a b → FundamentalGroup X x₀}
  (hΦ : IsPathCharacter Φ) (hinj : ∀ {a b : X} (p q : Quotient a b), Φ p = Φ q → p = q)
  (hloop : ∀ p : Quotient x₀ x₀, Φ p = (fromPath p)⁻¹)
include hΦ hinj hloop

/-- **Closed curves with conjugate values are freely homotopic.** -/
theorem loopHomotopic_iff_isConj {f g : C(ℝ, X)} (hf : Periodic f 1) (hg : Periodic g 1) :
    LoopHomotopic f g ↔ IsConj (arcValue Φ f 0 1) (arcValue Φ g 0 1) := by
  refine ⟨isConj_arcValue hΦ, fun h => ?_⟩
  let t : Path (0 : ℝ) 1 := ⟨⟨fun u => u, by fun_prop⟩, rfl, rfl⟩
  have hf1 : f 0 = f 1 := by simpa using (hf 0).symm
  have hg1 : g 0 = g 1 := by simpa using (hg 0).symm
  let p : Path (f 0) (f 0) := (t.map f.continuous).cast rfl hf1
  let q : Path (g 0) (g 0) := (t.map g.continuous).cast rfl hg1
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  have hmul : ∀ {a b c : X} (p : Quotient a b) (q : Quotient b c), Φ (p.trans q) = Φ p * Φ q :=
    fun p q => hΦ p q
  -- every element is the value of a path between two given points
  have hsurj : ∀ (a b : X) (c : FundamentalGroup X x₀), ∃ r : Path a b, Φ (mk r) = c := by
    intro a b c
    let u := mk (PathConnectedSpace.somePath a x₀)
    let v := mk (PathConnectedSpace.somePath x₀ b)
    obtain ⟨r, hr⟩ := Path.Homotopic.Quotient.mk_surjective
      (u.trans (Quotient.trans (toPath ((Φ u)⁻¹ * c * (Φ v)⁻¹)⁻¹) v))
    refine ⟨r, ?_⟩
    rw [hr, hmul, hmul, hloop]
    change Φ u * ((((Φ u)⁻¹ * c * (Φ v)⁻¹)⁻¹)⁻¹ * Φ v) = c
    group
  obtain ⟨r, hr⟩ := hsurj (f 0) (g 0) c⁻¹
  refine loopHomotopic_of_homotopic hf hg (p := p) (q := q) (fun _ => rfl) (fun _ => rfl) r ?_
  refine Path.Homotopic.Quotient.exact (hinj _ _ ?_)
  have hr' : Φ (mk r.symm) = (Φ (mk r))⁻¹ := by
    have h1 : Φ (Path.Homotopic.Quotient.refl (f 0)) = 1 :=
      mul_eq_left.1 ((hmul _ (.refl (f 0))).symm.trans
        (congrArg Φ (Path.Homotopic.Quotient.trans_refl (.refl (f 0)))))
    rw [eq_comm, inv_eq_iff_mul_eq_one, ← hmul, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_symm, h1]
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, hmul, hmul, hr', hr,
    arcValue_eq Φ f t (p := p) fun _ => rfl, arcValue_eq Φ g t (p := q) fun _ => rfl, ← hc]
  group

/-- A closed curve is null-homotopic exactly if its value is trivial. -/
theorem exists_loopHomotopic_const_iff {f : C(ℝ, X)} (hf : Periodic f 1) :
    (∃ z, LoopHomotopic f fun _ => z) ↔ arcValue Φ f 0 1 = 1 := by
  have h1 : ∀ z, LoopHomotopic f (fun _ => z) ↔ arcValue Φ f 0 1 = 1 := fun z => by
    rw [← isConj_one_left, ← arcValue_const hΦ z (0 : ℝ) 1]
    exact loopHomotopic_iff_isConj hΦ hinj hloop (g := .const ℝ z) hf fun _ => rfl
  simp [h1]

/-- Closed curves are freely homotopic up to their direction exactly if their values are conjugate
up to inversion. -/
theorem unorientedHomotopic_iff {f g : C(ℝ, X)} (hf : Periodic f 1) (hg : Periodic g 1) :
    UnorientedHomotopic f g ↔
      conjInv (FundamentalGroup X x₀) (arcValue Φ f 0 1) (arcValue Φ g 0 1) := by
  have h1 : arcValue Φ (g.comp ⟨fun u => -1 * u, by fun_prop⟩) 0 1 = (arcValue Φ g 0 1)⁻¹ := by
    have h2 : g.comp ⟨fun u => u - 1, by fun_prop⟩ = g := ContinuousMap.ext fun u => hg.sub_eq u
    have h3 := arcValue_comp Φ g ⟨fun u => u - 1, by fun_prop⟩ (0 : ℝ) 1
    rw [h2] at h3
    rw [h3, ← arcValue_symm hΦ, arcValue_comp]
    simp
  have h2 : LoopHomotopic f (fun u => g (-1 * u)) ↔
      IsConj (arcValue Φ f 0 1) (arcValue Φ g 0 1)⁻¹ := by
    rw [← h1]
    refine loopHomotopic_iff_isConj hΦ hinj hloop (g := g.comp ⟨fun u => -1 * u, by fun_prop⟩) hf
      fun u => ?_
    change g (-1 * (u + 1)) = g (-1 * u)
    rw [mul_add, mul_one, ← sub_eq_add_neg, hg.sub_eq]
  have h3 := loopHomotopic_iff_isConj hΦ hinj hloop hf hg
  refine ⟨?_, ?_⟩
  · rintro ⟨ε, rfl | rfl, h⟩
    · exact Or.inl (h3.1 (by simpa using h))
    · exact Or.inr (h2.1 h)
  · rintro (h | h)
    · exact ⟨1, Or.inl rfl, by simpa using h3.2 h⟩
    · exact ⟨-1, Or.inr rfl, h2.2 h⟩

end Loops

section

variable {G : Type*} [Group G] {a b : G}

/-- Elements have the same class exactly if they are conjugate up to inversion. -/
theorem loopClass_eq_iff : loopClass a = loopClass b ↔ conjInv G a b := by
  refine ⟨fun h => ?_, loopClass_eq⟩
  by_cases hb : b = 1
  · have ha : a = 1 := loopClass_eq_none.1 (h.trans (loopClass_eq_none.2 hb))
    exact ha ▸ hb ▸ (conjInv G).refl' 1
  · have ha : a ≠ 1 := fun ha => hb (loopClass_eq_none.1 (h.symm.trans (loopClass_eq_none.2 ha)))
    rw [loopClass, loopClass, if_neg ha, if_neg hb] at h
    exact _root_.Quotient.exact (Option.some_injective _ h)

end

universe v

variable {F : Type v} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {m n : ℕ} {x : Fin m → ℝ → F} {y : Fin n → ℝ → F}
  {o : _root_.Manifold.Orientation (𝓡∂ 2) F} {C : Type*}

namespace CrossingMap

/-- **The classes of the circles** of the map of two systems of curves. The faces with sum one are
those with a null-homotopic boundary walk, and by `hdisc` a null-homotopic circle of a smoothing
gives a region which is a disc. -/
theorem exists_circleClasses [ConnectedSpace F] [Fintype C] [DecidableEq C]
    (h : IsTransversePair x y) (M : CrossingMap o x y C) {u : C × ZMod 4 → ℤ}
    (hu : ∀ d, classSum (region M.e fun _ => none) u d ≤ 1)
    (hu' : ∀ d, classSum (region M.e fun _ => none) u d = 1 ↔ M.IsDiscFace d)
    (hdisc : ∀ s d, (∃ z, LoopHomotopic (M.walk s d) fun _ => z) →
      ∃ d', chips M.e u (fun c => some (s c)) d' = -2) :
    ∃ (I : Type v) (K : CircleClasses M.e u I),
      (∀ s d, K.cls s d = none ↔ ∃ z, LoopHomotopic (M.walk s d) fun _ => z) ∧
        ∀ s d s' d', K.cls s d = K.cls s' d' ↔
          UnorientedHomotopic (M.walk s d) (M.walk s' d') := by
  have : LocallyPathConnectedSpace F :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨x₀⟩ := ‹ConnectedSpace F›.toNonempty
  obtain ⟨Φ, hΦ, hinj, hloop⟩ := exists_isPathCharacter x₀
  let w : ∀ s d, C(ℝ, F) := fun s d => ⟨M.walk s d, M.continuous_orbitLoop h (fun _ => rfl) d⟩
  have hw : ∀ s d, Periodic (w s d) 1 := fun s d =>
    (periodic_orbitLoop : Periodic (M.walk s d) 1)
  have hval : ∀ s d, arcValue Φ (w s d) 0 1 = circleHol M.e (M.hol Φ h) s d := fun s d =>
    M.arcValue_orbitLoop h hΦ (fun _ => rfl) d
  have h1 : ∀ s d, circleHol M.e (M.hol Φ h) s d = 1 ↔ ∃ z, LoopHomotopic (M.walk s d) fun _ => z :=
    fun s d => by rw [← hval, ← exists_loopHomotopic_const_iff hΦ hinj hloop (hw s d)]; rfl
  refine ⟨_, CircleClasses.ofHolonomy M.e_e (M.e_ne h) (M.hol_e h hΦ) hu
    (fun d hd => ((hu' d).1 hd).turn_eq_one h hΦ) fun s d hd => hdisc s d ((h1 s d).1 hd),
    fun s d => loopClass_eq_none.trans (h1 s d), fun s d s' d' => loopClass_eq_iff.trans ?_⟩
  rw [← hval, ← hval]
  exact (unorientedHomotopic_iff hΦ hinj hloop (hw s d) (hw s' d')).symm

end CrossingMap

end FurtherProofs.ClosedPositivity
