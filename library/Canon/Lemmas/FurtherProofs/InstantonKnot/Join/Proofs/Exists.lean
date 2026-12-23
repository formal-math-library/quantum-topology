/-
Joins of two tubes exist and are oriented.
-/
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Crosswise

/-!
# Existence of joins

## Main results

* `FurtherProofs.InstantonKnot.Join.exists_isJoin`: two tubes in a manifold have a join.
* `FurtherProofs.InstantonKnot.Join.IsJoin.exists_orientation`: a join is oriented if both tubes
  preserve orientation.
-/

open scoped Manifold ContDiff Topology
open Set Topology Filter Function TopologicalSpace

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S X Z : Type} [TopologicalSpace S] [ChartedSpace H' S] [TopologicalSpace X]
  [ChartedSpace H X]

/-- A map of an open subset extends. -/
theorem exists_extend {A : Opens X} [Nonempty Z] (f : A → Z) :
    ∃ g : X → Z, ∀ a : A, g a = f a :=
  ⟨extend Subtype.val f fun _ => Classical.arbitrary Z, Subtype.val_injective.extend_apply f _⟩

/-- Joins exist. -/
theorem exists_isJoin [IsManifold I ∞ X] [CompactSpace S] [T2Space X]
    [SecondCountableTopology X] {Φ : (S ⊕ S) × ℂ → X} (hΦ : IsTubePair I J Φ) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace H Z) (_ : IsManifold I ∞ Z)
      (_ : T2Space Z) (_ : SecondCountableTopology Z) (i : X → Z) (r : S × ℂ → Z),
      IsJoin I J Φ i r := by
  rcases isEmpty_or_nonempty S with hS | hS
  · refine ⟨X, _, _, ‹_›, ‹_›, ‹_›, id, fun p => isEmptyElim p.1, ?_⟩
    have h : slits Φ = ∅ := by
      rw [slits, image_eq_empty]
      exact eq_empty_of_isEmpty _
    refine ⟨fun x _ => (Diffeomorph.refl I X ∞).isLocalDiffeomorph x, injOn_id _,
      fun p => isEmptyElim p.1, fun p => isEmptyElim p.1, fun s => isEmptyElim s,
      fun s => isEmptyElim s, fun s => isEmptyElim s, fun z => Or.inl ?_⟩
    rw [h, compl_empty, image_id]
    trivial
  obtain ⟨A, B, D, h, hD⟩ := hΦ.exists_isCrossGluing
  have hB : ∀ p : S × ℂ, p.2 ≠ 0 → Φ (.inl p.1, p.2) ∈ B := fun p hp =>
    (h.mem_right_iff _).2 ⟨p, hp, rfl⟩
  have : Nonempty D.Space :=
    ⟨D.inl ⟨_, hB (Classical.arbitrary S, 1) one_ne_zero⟩⟩
  obtain ⟨i, hi⟩ := exists_extend D.inr
  obtain ⟨j, hj⟩ := exists_extend D.inl
  have hA : ∀ x, x ∉ slits Φ ↔ x ∈ A := fun x => (h.mem_left_iff x).symm
  have hij : ∀ p : S × ℂ, p.2 ≠ 0 → ‖p.2‖ ≠ 1 → j (Φ (.inl p.1, p.2)) = i (cross Φ p) := by
    intro p hp hp1
    rw [← h.coe_apply p (hB p hp) hp1, hi, hj ⟨_, hB p hp⟩, D.inr_σ ((h.mem_iff p _).2 hp1)]
  refine ⟨D.Space, _, _, Manifold.OpenGluing.isManifold hD, h.t2Space hΦ,
    D.secondCountableTopology, i, fun p => j (Φ (.inl p.1, p.2)), fun x hx => ?_, ?_,
    fun p hp => ?_, ?_, fun s u hu => ?_, fun s u hu hu1 => ?_, fun s u hu => ?_, fun z => ?_⟩
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (Manifold.isLocalDiffeomorph_subtype_val A ⟨x, (hA x).1 hx⟩)
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD _) (Eventually.of_forall hi)
  · intro x hx y hy hxy
    have h1 := (hi ⟨x, (hA x).1 hx⟩).symm.trans (hxy.trans (hi ⟨y, (hA y).1 hy⟩))
    exact congrArg Subtype.val (D.inr_injective h1)
  · have h1 : ∀ b : B, IsLocalDiffeomorphAt I I ∞ j b := fun b =>
      Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        (Manifold.isLocalDiffeomorph_subtype_val B b)
        (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD _) (Eventually.of_forall hj)
    exact (hΦ.isLocalDiffeomorph_inl p).comp (g := j) _ _ (h1 ⟨_, hB p hp⟩)
  · intro p hp q hq hpq
    have h1 := (hj ⟨_, hB p hp⟩).symm.trans (hpq.trans (hj ⟨_, hB q hq⟩))
    exact hΦ.injective_inl (congrArg Subtype.val (D.inl_injective h1))
  · have h1 := hij (s, u) (norm_pos_iff.1 (one_pos.trans hu)) hu.ne'
    rwa [cross, if_pos hu] at h1
  · have h1 := hij (s, u) hu hu1.ne
    rwa [cross, if_neg hu1.not_gt] at h1
  · rintro ⟨x, hx, hxu⟩
    have hu0 : u ≠ 0 := norm_pos_iff.1 (hu ▸ one_pos)
    have h1 := (hj ⟨_, hB (s, u) hu0⟩).symm.trans (hxu.symm.trans (hi ⟨x, (hA x).1 hx⟩))
    exact (h.mem_iff (s, u) (hB (s, u) hu0)).1 (D.inl_eq_inr_iff.1 h1).1 hu
  · obtain ⟨b | a, rfl⟩ := D.surjective_proj z
    · obtain ⟨p, hp, hpb⟩ := (h.mem_right_iff b).1 b.2
      have h1 : j (Φ (.inl p.1, p.2)) = D.inl b := by rw [hpb, hj]
      by_cases hp1 : ‖p.2‖ = 1
      · exact Or.inr ⟨p.1, p.2, hp1, h1⟩
      · exact Or.inl ⟨cross Φ p, cross_notMem hΦ hp hp1, (hij p hp hp1).symm.trans h1⟩
    · exact Or.inl ⟨a, (hA a).2 a.2, hi a⟩

/-- The two parts of a join are related by the crosswise map. -/
theorem IsJoin.apply_eq {Φ : (S ⊕ S) × ℂ → X} [TopologicalSpace Z] [ChartedSpace H Z] {i : X → Z}
    {r : S × ℂ → Z} (h : IsJoin I J Φ i r) {p : S × ℂ} (hp : p.2 ≠ 0) (hp1 : ‖p.2‖ ≠ 1) :
    r p = i (cross Φ p) := by
  rw [cross]
  split_ifs with h1
  · exact h.apply_eq_inl p.1 p.2 h1
  · exact h.apply_eq_inr p.1 p.2 hp (lt_of_le_of_ne (not_lt.1 h1) hp1)

/-- Joins are oriented. -/
theorem IsJoin.exists_orientation [FiniteDimensional ℝ E] [CompactSpace S] [T2Space X]
    [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ X] [IsManifold I 1 X]
    [IsManifold (J.prod 𝓘(ℝ, ℂ)) 1 (S × ℂ)] [IsManifold I 1 Z]
    {Φ : (S ⊕ S) × ℂ → X} (hΦ : IsTubePair I J Φ) {i : X → Z} {r : S × ℂ → Z}
    (h : IsJoin I J Φ i r) (o : Manifold.Orientation I X)
    (o' : Manifold.Orientation (J.prod 𝓘(ℝ, ℂ)) (S × ℂ))
    (hl : o'.Preserves o fun p => Φ (.inl p.1, p.2))
    (hr : o'.Preserves o fun p => Φ (.inr p.1, p.2)) :
    ∃ oZ : Manifold.Orientation I Z, (∀ x ∉ slits Φ, o.PreservesAt oZ i x) ∧
      ∀ p : S × ℂ, p.2 ≠ 0 → o'.PreservesAt oZ r p := by
  rcases isEmpty_or_nonempty S with hS | hS
  · have hs : ∀ x, x ∉ slits Φ := by
      rintro x ⟨p, -, -⟩
      exact isEmptyElim p.1
    have hi : Surjective i := fun z => by
      obtain ⟨x, -, hx⟩ | ⟨s, -⟩ := h.cover z
      · exact ⟨x, hx⟩
      · exact isEmptyElim s
    obtain ⟨oZ, hoZ, -⟩ := Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph
      (by simp) o (fun x => h.isLocalDiffeomorphAt_left x (hs x)) hi
      fun x y hxy => ⟨id, h.injOn_left (hs x) (hs y) hxy, Eventually.of_forall fun _ => rfl,
        mdifferentiableAt_id, Manifold.Orientation.preservesAt_id _ _⟩
    exact ⟨oZ, fun x _ => hoZ x, fun p => isEmptyElim p.1⟩
  obtain ⟨A, B, D, hG, hD⟩ := hΦ.exists_isCrossGluing
  let T : S × ℂ → X := fun p => Φ (.inl p.1, p.2)
  have hinv : ∀ p, invFun T (T p) = p := leftInverse_invFun hΦ.injective_inl
  have hB : ∀ b : B, ∃ p : S × ℂ, p.2 ≠ 0 ∧ T p = b := fun b => (hG.mem_right_iff b).1 b.2
  have hE' : FiniteDimensional ℝ E' := by
    have p : S × ℂ := (Classical.arbitrary S, 0)
    have e : (E' × ℂ) ≃L[ℝ] E :=
      (hΦ.isLocalDiffeomorph_inl p).mfderivToContinuousLinearEquiv (by simp)
    have h1 : FiniteDimensional ℝ (E' × ℂ) := e.toLinearEquiv.symm.finiteDimensional
    exact FiniteDimensional.of_injective (LinearMap.inl ℝ E' ℂ) LinearMap.inl_injective
  have hD1 : D.IsSmooth I 1 := ⟨fun x hx => (hD.1 x hx).of_le (by simp),
    fun x hx => (hD.2 x hx).of_le (by simp)⟩
  have hDm : IsManifold I 1 D.Space := Manifold.OpenGluing.isManifold hD1
  -- the crosswise map on the tube
  have hσ : ∀ b ∈ D.U, ∃ p : S × ℂ, p.2 ≠ 0 ∧ ‖p.2‖ ≠ 1 ∧ T p = b ∧ (D.σ b : X) = cross Φ p := by
    rintro ⟨b, hb⟩ hbU
    obtain ⟨p, hp, rfl⟩ := (hG.mem_right_iff b).1 hb
    have hp1 := (hG.mem_iff p hb).1 hbU
    exact ⟨p, hp, hp1, rfl, hG.coe_apply p hb hp1⟩
  have hjU : ∀ b ∈ D.U, r (invFun T b) = i (D.σ b) := by
    intro b hb
    obtain ⟨p, hp, hp1, hpb, h1⟩ := hσ b hb
    rw [h1, ← hpb, hinv, h.apply_eq hp hp1]
  have hj : ∀ b : B, IsLocalDiffeomorphAt I I ∞ (fun x => r (invFun T x)) b := by
    intro b
    obtain ⟨p, hp, hpb⟩ := hB b
    rw [← hpb]
    exact hΦ.isLocalDiffeomorphAt_comp_invFun (h.isLocalDiffeomorphAt_right p hp)
  let f : D.Space → Z := D.desc (fun b => r (invFun T b)) fun a => i a
  have hfi : ∀ a : A, f (D.inr a) = i a := D.desc_inr hjU
  have hi : ∀ a : A, IsLocalDiffeomorphAt I I ∞ i a := fun a =>
    h.isLocalDiffeomorphAt_left a ((hG.mem_left_iff a).1 a.2)
  have hf : IsLocalDiffeomorph I I ∞ f := Manifold.OpenGluing.isLocalDiffeomorph_desc hD hjU
    (fun b => (Manifold.isLocalDiffeomorph_subtype_val B b).comp _ _ (hj b))
    fun a => (Manifold.isLocalDiffeomorph_subtype_val A a).comp _ _ (hi a)
  have hsurj : Surjective f := by
    intro z
    rcases h.cover z with ⟨x, hx, rfl⟩ | ⟨s, u, hu, rfl⟩
    · exact ⟨D.inr ⟨x, (hG.mem_left_iff x).2 hx⟩, hfi _⟩
    · exact ⟨D.inl ⟨T (s, u), (hG.mem_right_iff _).2 ⟨_, norm_pos_iff.1 (hu ▸ one_pos), rfl⟩⟩,
        congrArg r (hinv _)⟩
  have hinj : Injective f := by
    refine D.injective_desc hjU (fun b c hbc => ?_) (fun a c hac => ?_) fun b a hba => ?_
    · obtain ⟨p, hp, hpb⟩ := hB b
      obtain ⟨q, hq, hqc⟩ := hB c
      simp only [← hpb, ← hqc, hinv] at hbc
      exact Subtype.ext (hpb.symm.trans ((congrArg T (h.injOn_right hp hq hbc)).trans hqc))
    · exact Subtype.ext (h.injOn_left ((hG.mem_left_iff a).1 a.2) ((hG.mem_left_iff c).1 c.2) hac)
    · have hb : b ∈ D.U := by
        obtain ⟨b, hb⟩ := b
        obtain ⟨p, hp, rfl⟩ := (hG.mem_right_iff b).1 hb
        refine (hG.mem_iff p hb).2 fun hp1 => h.notMem p.1 p.2 hp1 ?_
        exact ⟨a, (hG.mem_left_iff a).1 a.2, hba.symm.trans (congrArg r (hinv p))⟩
      exact ⟨hb, Subtype.ext (h.injOn_left ((hG.mem_left_iff _).1 (D.σ b).2)
        ((hG.mem_left_iff a).1 a.2) ((hjU b hb).symm.trans hba))⟩
  have hor : ∀ b ∈ D.U, (o.restrictOpens B).PreservesAt (o.restrictOpens A) D.σ b := by
    intro b hb
    obtain ⟨p, hp, hp1, hpb, -⟩ := hσ b hb
    have h1 : IsLocalDiffeomorphAt I I ∞ (fun x => cross Φ (invFun T x)) (b : X) := by
      rw [← hpb]
      exact hΦ.isLocalDiffeomorphAt_comp_invFun (isLocalDiffeomorphAt_cross hΦ hp hp1)
    have h2 : o.PreservesAt o (fun x => cross Φ (invFun T x)) (b : X) := by
      rw [← hpb] at h1 ⊢
      refine Manifold.Orientation.PreservesAt.of_comp_right (hl p) ?_
        (h1.mdifferentiableAt (by simp)) ((hΦ.isLocalDiffeomorph_inl p).mdifferentiableAt (by simp))
      exact (preservesAt_cross hΦ hl hr hp hp1).congr_of_eventuallyEq
        (Eventually.of_forall fun q => congrArg (cross Φ) (hinv q).symm)
    refine Manifold.Orientation.PreservesAt.of_comp_left
      (o.restrictOpens_preserves A (D.σ b)) ?_
      ((Manifold.isLocalDiffeomorph_subtype_val A _).mdifferentiableAt (n := ∞) (by simp))
      ((hD.1 b hb).mdifferentiableAt (by simp))
    refine (h2.comp (o.restrictOpens_preserves B b) (h1.mdifferentiableAt (by simp))
      ((Manifold.isLocalDiffeomorph_subtype_val B _).mdifferentiableAt (n := ∞)
        (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [D.U.isOpen.mem_nhds hb] with c hc
    obtain ⟨q, -, -, hqc, h3⟩ := hσ c hc
    rw [comp_apply, comp_apply, h3, ← hqc, hinv]
  obtain ⟨oS, hoB, hoA⟩ := Manifold.OpenGluing.exists_orientation hD1 (o.restrictOpens B)
    (o.restrictOpens A) hor
  obtain ⟨oZ, hoZ, -⟩ := Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph
    (by simp) oS hf hsurj fun x y hxy => ⟨id, hinj hxy, Eventually.of_forall fun _ => rfl,
      mdifferentiableAt_id, Manifold.Orientation.preservesAt_id _ _⟩
  have hfd : ∀ z, MDifferentiableAt I I f z := fun z => (hf z).mdifferentiableAt (by simp)
  refine ⟨oZ, fun x hx => ?_, fun p hp => ?_⟩
  · let a : A := ⟨x, (hG.mem_left_iff x).2 hx⟩
    refine Manifold.Orientation.PreservesAt.of_comp_right (w := a) (o.restrictOpens_preserves A a)
      ?_ ((hi a).mdifferentiableAt (by simp))
      ((Manifold.isLocalDiffeomorph_subtype_val A _).mdifferentiableAt (n := ∞) (by simp))
    exact ((hoZ _).comp (hoA a) (hfd _) ((Manifold.OpenGluing.contMDiff_inr hD1).mdifferentiableAt
      one_ne_zero)).congr_of_eventuallyEq (Eventually.of_forall hfi)
  · let b : B := ⟨T p, (hG.mem_right_iff _).2 ⟨p, hp, rfl⟩⟩
    have h1 : o.PreservesAt oZ (fun x => r (invFun T x)) (T p) := by
      refine Manifold.Orientation.PreservesAt.of_comp_right (w := b)
        (o.restrictOpens_preserves B b) ?_ ((hj b).mdifferentiableAt (by simp))
        ((Manifold.isLocalDiffeomorph_subtype_val B _).mdifferentiableAt (n := ∞) (by simp))
      exact (hoZ _).comp (hoB b) (hfd _) ((Manifold.OpenGluing.contMDiff_inl hD1).mdifferentiableAt
        one_ne_zero)
    exact (h1.comp (hl p) ((hj b).mdifferentiableAt (by simp))
      ((hΦ.isLocalDiffeomorph_inl p).mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (Eventually.of_forall fun q => congrArg r (hinv q))

end FurtherProofs.InstantonKnot.Join
