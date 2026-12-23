/-
A Clifford sphere in a covering, against all translates.
-/
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.CliffordSpheres

/-!
# A sphere dual to one translate of a disc

Let a group act on a four-manifold `E` so that the translates of a disc and of a capped torus are
a system in general position, and the disc meets the torus near `(1, 1)` only in the translate by
`1`, once.  Folding the torus along its cap gives a framed sphere dual to the disc, with number
zero with the other translates of the disc and with all translates of itself; the folding can be
taken as thin as needed.

## Main results

* `FurtherProofs.CyclicFour.exists_sheetSphere`: the sphere.
-/

open Set Function Filter Topology Metric Manifold SimplyConnectedFour
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.CyclicFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

attribute [local instance] Manifold.HalfSpace.SphereModel.fact_finrank

variable {E G : Type*} [TopologicalSpace E] [T2Space E] [ChartedSpace (EuclideanHalfSpace 4) E]
  [IsManifold (𝓡∂ 4) ∞ E] [Group G] [MulAction G E] {fl : EuclideanSpace ℝ (Fin 2) → E}
  {Γl : ℂ × ℂ → E} {C : Set E} {D : Set (EuclideanSpace ℝ (Fin 2))}

/-- **A sphere dual to one translate.** -/
theorem exists_sheetSphere [DecidableEq G]
    (h : IsCliffordSystem (fun (x : G) a => x • fl a) fun (x : G) w => x • Γl w)
    (hint : ∀ m : E, (𝓡∂ 4).IsInteriorPoint m) (o : Manifold.Orientation (𝓡∂ 4) E)
    (hsm : ∀ x : G, ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 fun e : E => x • e)
    (hC : MapsTo Γl cappedTorus (interior C)) (hD : IsCompact D)
    (hDC : ∀ (x : G) a, x • fl a ∈ C → a ∈ D)
    (hfin : {x : G | (∃ a, x • fl a ∈ C) ∨ ∃ e ∈ C, x • e ∈ C}.Finite)
    (hn : ∀ oT : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ, oT.Preserves (sphereOrientation 2) eastPoint →
      ∀ x : G, ∑ᶠ p ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ eastDomain,
        intersectionSign (Manifold.Orientation.euclidean 2) oT o (fun a => x • fl a) (eastMap Γl)
          p.1 p.2 = if x = 1 then 1 else 0)
    {Q : ℝ → Prop} (hQ : ∀ᶠ s in 𝓝[>] (0 : ℝ), Q s) :
    ∃ g : FramedImmersedSphere E, (∃ s, Q s ∧ g.core = fun x => Γl (foldCore (s ^ 2) x)) ∧
      (∀ p, g.toFun p ∈ C) ∧
      (∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)), ∀ x : G,
        Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (fun a => x • fl a) (g.pushoff v) ∧
        intersectionNumber (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
          (fun a => x • fl a) (g.pushoff v) = if x = 1 then 1 else 0) ∧
      (∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)), ∀ x : G,
        Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (fun u => x • g.core u) (g.pushoff v) ∧
        intersectionNumber (sphereOrientation 2) (sphereOrientation 2) o
          (fun u => x • g.core u) (g.pushoff v) = 0) ∧
      ∑ᶠ p ∈ {p : S2 × S2 | p.1 ≠ p.2},
        intersectionSign (sphereOrientation 2) (sphereOrientation 2) o g.core g.core p.1 p.2 = 0 := by
  classical
  set A := {x : G | (∃ a, x • fl a ∈ C) ∨ ∃ e ∈ C, x • e ∈ C}
  have hone : (fun w => (1 : G) • Γl w) = Γl := funext fun w => one_smul G _
  obtain ⟨oT, hoT⟩ := exists_preserves_eastPoint
  obtain ⟨E₀, hEne, hEm⟩ := h.exists_capMeetings_self 1
  have hloc := h.isLocalDiffeomorphAt 1
  simp only [hone] at hEm hloc
  have hdisc : ∀ x : G, DiscMeetings (fun a => x • fl a) Γl := fun x =>
    ⟨h.smooth_disc x, hone ▸ h.eventually_smooth 1, ⟨D, hD, fun w hw =>
      mem_of_superset ((hloc w hw).contMDiffAt.continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds (hC hw))) fun v hv a he =>
          hDC x a (interior_subset (show x • fl a ∈ interior C from he ▸ hv))⟩,
      hone ▸ h.disc_meeting 1 x, hone ▸ h.transverse_cap 1 x, hone ▸ h.transverse_east 1 x⟩
  have hsq : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_pow 2).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => pow_pos hs 2⟩
  have hle := h.eventually_encard_le 1
  simp only [one_smul] at hle
  have hcr := fun (x : G) (hx : x ≠ 1) => eventually_foldCore_meetings (h.capMeetings hx) o
  simp only [one_smul] at hcr
  obtain ⟨s, hs, hself, hcross, hf, hcard, hg⟩ := (hQ.and ((eventually_foldCore_meetings hEm o).and
    (((eventually_all_finite hfin).2 fun x _ => eventually_imp_distrib_left.2 (hcr x)).and
    (((eventually_all_finite hfin).2 fun x _ =>
      eventually_disc_meetings (hdisc x) (Manifold.Orientation.euclidean 2) hoT o).and
    (hsq.eventually (hle.and
      (eventually_exists_foldedSphere hloc hint isOpen_interior hC))))))).exists
  obtain ⟨g, hgc, hgC⟩ := hg ⟨hcard, fun x _ y _ hne he => hself.2.1 (x, y) (fun _ => hne) he⟩
  have hgC' : ∀ p, g.toFun p ∈ C := fun p => interior_subset (hgC (mem_range_self p))
  have h0 : ∑ᶠ p ∈ {p : S2 × S2 | p.1 ≠ p.2}, intersectionSign (sphereOrientation 2)
      (sphereOrientation 2) o g.core g.core p.1 p.2 = 0 := by
    rw [hgc, ← show countedPairs (α := S2) E₀ = {p : S2 × S2 | p.1 ≠ p.2} by
      simp [countedPairs, hEne]]
    exact hself.2.2
  have hcore : ContMDiff (𝓡 2) (𝓡∂ 4) 1 g.core := DiscEmbedding.contMDiff_pushoff g 0
  have hA1 : (1 : G) ∈ A := by
    by_contra h1
    have hzero := hn oT hoT 1
    rw [if_pos rfl, finsum_mem_eq_zero_of_forall_eq_zero fun q _ => intersectionSign_of_ne
      fun he => h1 (Or.inl ⟨q.1, he ▸ interior_subset (hC (Or.inl (eastBranch_zero_mem q.2)))⟩)]
      at hzero
    exact zero_ne_one hzero
  refine ⟨g, ⟨s, hs, hgc⟩, hgC', ?_, ?_, h0⟩
  · have hA : ∀ x ∈ A, g.HasIntersectionNumber o (Manifold.Orientation.euclidean 2)
        (fun a => x • fl a) (if x = 1 then 1 else 0) := fun x hx =>
      hasIntersectionNumber_of_transverse (h.smooth_disc x) g o _ hD
        (fun a p he => hDC x a (he ▸ hgC' p)) (hgc ▸ (hf x hx).1)
        (by rw [hgc, (hf x hx).2.2, hn oT hoT])
    filter_upwards [(eventually_all_finite hfin).2 hA] with v hv x
    by_cases hx : x ∈ A
    · exact hv x hx
    have hno : ∀ a u, x • fl a ≠ g.pushoff v u := fun a u he => hx (Or.inl ⟨a, he ▸ hgC' (u, v)⟩)
    refine ⟨fun a u he => absurd he (hno a u), ?_⟩
    rw [if_neg fun h1 : x = 1 => hx (h1 ▸ hA1)]
    exact finsum_eq_zero_of_forall_eq_zero fun q => intersectionSign_of_ne (hno q.1 q.2)
  · have hA : ∀ x ∈ A, g.HasIntersectionNumber o (sphereOrientation 2) (fun u => x • g.core u) 0 :=
      fun x hx => by
      by_cases h1 : x = 1
      · subst h1
        simp only [one_smul]
        exact hasIntersectionNumber_core_self g o h0
      obtain ⟨-, ht, hs⟩ := hcross x hx h1
      refine hasIntersectionNumber_of_transverse ((hsm x).comp hcore) g o _ isCompact_univ
        (fun _ _ _ => trivial) ?_ ?_
      · rw [hgc]
        exact fun a b he => ht (a, b) (fun he' => absurd he' not_nonempty_empty) he
      · rw [show countedPairs (α := S2) ∅ = univ by simp [countedPairs], finsum_mem_univ] at hs
        rw [hgc]
        exact hs
    filter_upwards [(eventually_all_finite hfin).2 hA] with v hv x
    by_cases hx : x ∈ A
    · exact hv x hx
    have hno : ∀ a u, x • g.core a ≠ g.pushoff v u := fun a u he =>
      hx (Or.inr ⟨g.core a, hgC' _, he ▸ hgC' (u, v)⟩)
    exact ⟨fun a u he => absurd he (hno a u),
      finsum_eq_zero_of_forall_eq_zero fun q => intersectionSign_of_ne (hno q.1 q.2)⟩

end FurtherProofs.CyclicFour
