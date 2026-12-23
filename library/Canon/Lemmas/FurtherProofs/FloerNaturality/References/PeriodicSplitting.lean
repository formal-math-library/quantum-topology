/-
Triply periodic domains with two families of one span.
-/
import Canon.Lemmas.FloerTheory.TriangleEdges.FreeLoops
import Canon.Lemmas.FloerAnalysis.CLS.Periodic
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FloerAnalysis.ISO.PairDomains
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleWeights

/-!
# Splitting triply periodic domains

In a triple with one basepoint let two families with a common generator span the same windings.
The domains of loops at the generator have all jumps across one of the two families, so every
multi-periodic domain is, off the circles, the sum of a periodic domain of these two families and
one of another pair.

## Main results

* `FurtherProofs.FloerNaturality.exists_isPeriodicDomain_of_hasJump_zero`: domains that do not
  jump across a family.
* `FurtherProofs.FloerNaturality.exists_add_of_isMultiPeriodicDomain`: the splitting.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerTheory.TriangleEdges (exists_loop_jumps_second)
open scoped Manifold

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- **Domains that do not jump across the third family** of a triple are periodic domains of the two
others, after a change of their values on the circles. -/
theorem exists_isPeriodicDomain_of_hasJump_zero (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hall : ∀ a, a = i ∨ a = j ∨ a = l) {φ : D.Surface → ℤ} (hφ : D.IsMultiPeriodicDomain φ)
    (hjump : ∀ k θ, D.curve l k (Circle.exp θ) ∉ circleSet (D.curve i) ∪ circleSet (D.curve j) →
      HasJump φ (D.curve l k) θ 0) :
    ∃ P : D.Surface → ℤ,
      IsPeriodicDomain univ (circleSet (D.curve i)) (circleSet (D.curve j)) (range D.w) P ∧
      ∀ p ∉ ⋃ a, circleSet (D.curve a), P p = φ p := by
  set a := circleSet (D.curve i)
  set b := circleSet (D.curve j)
  set c := circleSet (D.curve l)
  set C := ⋃ a, circleSet (D.curve a) with hC
  have hsub : ∀ m, circleSet (D.curve m) ⊆ C := fun m =>
    subset_iUnion (fun m => circleSet (D.curve m)) m
  have hCeq : C ⊆ a ∪ b ∪ c := iUnion_subset fun m => by
    rcases hall m with rfl | rfl | rfl
    exacts [subset_union_left.trans subset_union_left, subset_union_right.trans subset_union_left,
      subset_union_right]
  have hcl : ∀ m, IsClosed (circleSet (D.curve m)) := fun m =>
    isClosed_familySet D.isCurveFamily_curve m
  have hCc : IsClosed C := isClosed_iUnion_of_finite hcl
  have hother : (⋃ m ∈ {m | m ≠ i}, ⋃ k, range (D.curve m k)) ⊆ b ∪ c :=
    iUnion₂_subset fun m hm => by
      rcases hall m with rfl | rfl | rfl
      exacts [absurd rfl hm, subset_union_left, subset_union_right]
  have hφc : ContinuousOn φ Cᶜ := (hφ.isSplit i).continuousOn.mono (compl_subset_compl.2
    (union_subset (hsub i) (iUnion₂_subset fun m _ => hsub m)))
  -- one value near every point off the first two families
  have hloc : ∀ u ∈ (a ∪ b)ᶜ, u ∈ closure Cᶜ ∧ ∃ l, ∀ᶠ y in 𝓝 u, y ∈ Cᶜ → φ y = l := by
    intro u hu
    by_cases huc : u ∈ c
    · obtain ⟨k, v, rfl⟩ := mem_iUnion.1 huc
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective v
      exact HS.exists_eventually_eq_of_hasJump_zero hCc
        (fun x hx y hy => eq_of_continuousOn_of_isPreconnected hφc
          isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hy
          (mem_connectedComponentIn hx))
        (D.isCurveFamily_curve l) ((hcl i).union (hcl j)) (hsub l)
        (fun x hx => (hCeq hx).elim Or.inr Or.inl) hu (hjump k θ hu)
    · have huC : u ∈ Cᶜ := fun hm => (hCeq hm).elim hu huc
      exact ⟨subset_closure huC, φ u, (Surgery.eventually_eq_of_continuousOn hCc.isOpen_compl hφc
        huC).mono fun _ hy _ => hy⟩
  choose! hclos v hv using hloc
  have hlim : ∀ u ∈ (a ∪ b)ᶜ, Tendsto φ (𝓝[Cᶜ] u) (𝓝 (v u)) := fun u hu =>
    tendsto_const_nhds.congr' ((eventually_nhdsWithin_iff.2 (hv u hu)).mono fun _ h => h.symm)
  set P := extendFrom Cᶜ φ
  have hPc : ContinuousOn P (a ∪ b)ᶜ := continuousOn_extendFrom hclos fun u hu => ⟨_, hlim u hu⟩
  have hPC : ∀ x ∉ C, P x = φ x := fun x hx => extendFrom_eq (subset_closure hx) (hφc x hx)
  refine ⟨P, isPeriodicDomain_of_isSplit (fun p => ?_) ?_, hPC⟩
  · by_cases hpa : p ∈ a
    swap
    · exact ⟨aᶜ, (hcl i).isOpen_compl, hpa, 0, P, continuousOn_const,
        hPc.mono fun x hx hm => hm.elim hx.1 hx.2, fun x _ => (zero_add _).symm⟩
    by_cases hpb : p ∈ b
    swap
    · exact ⟨bᶜ, (hcl j).isOpen_compl, hpb, P, 0, hPc.mono fun x hx hm => hm.elim hx.2 hx.1,
        continuousOn_const, fun x _ => (add_zero _).symm⟩
    have hpc : p ∉ c := fun hm => by
      obtain ⟨k₁, h₁⟩ := mem_iUnion.1 hpa
      obtain ⟨k₂, h₂⟩ := mem_iUnion.1 hpb
      obtain ⟨k₃, h₃⟩ := mem_iUnion.1 hm
      exact (D.no_triple_point i j l hij hjl hil k₁ k₂ k₃).le ⟨⟨h₁, h₂⟩, h₃⟩
    obtain ⟨U, hU, hpU, f, g, hf, hg, hfg⟩ := hφ.isSplit i p
    refine ⟨U \ c, hU.sdiff (hcl l), ⟨hpU, hpc⟩, f, g, hf.mono fun x hx => ⟨hx.1.1, hx.2⟩,
      hg.mono fun x hx => ⟨hx.1.1, fun hm => (hother hm).elim hx.2 hx.1.2⟩, fun x hx => ?_⟩
    rw [hPC x fun hm => (hCeq hm).elim hx.2 hx.1.2, hfg x ⟨hx.1.1, fun hm => hm.elim
      (fun h => hx.2 (Or.inl h)) fun h => (hother h).elim (fun h => hx.2 (Or.inr h)) hx.1.2⟩]
  · rintro _ ⟨m, rfl⟩
    rw [hPC _ fun h => by
      obtain ⟨a, h⟩ := mem_iUnion.1 h
      exact D.w_notMem m a h]
    exact (hφ i).2.1 _ (mem_range_self m)

/-- **Splitting.**  In a triple with one basepoint of which two families with a common generator
span the same windings a multi-periodic domain is, off the circles, a sum of periodic domains of two
pairs. -/
theorem exists_add_of_isMultiPeriodicDomain (hk : D.k = 1) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) (hall : ∀ a, a = i ∨ a = j ∨ a = l)
    (hspan : windingSpan (range (range ∘ D.curve j)) = windingSpan (range (range ∘ D.curve l)))
    (y : D.Generator j l) {φ : D.Surface → ℤ} (hφ : D.IsMultiPeriodicDomain φ) :
    ∃ P P' : D.Surface → ℤ,
      IsPeriodicDomain univ (circleSet (D.curve i)) (circleSet (D.curve j)) (range D.w) P ∧
      IsPeriodicDomain univ (circleSet (D.curve j)) (circleSet (D.curve l)) (range D.w) P' ∧
      ∀ p ∉ ⋃ a, circleSet (D.curve a), φ p = P p + P' p := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  let m : Fin D.k := ⟨0, by omega⟩
  have hd : 2 ≤ D.d ∨ (D.d = 1 ∧ D.genus ≤ 1) := by
    have := D.d_add_one
    have := D.d_pos
    omega
  -- the jumps across the third family
  choose A hA using fun k => Surgery.exists_hasJump_of_isSplit (D.isCurveFamily_curve l)
    ((Set.toFinite _).isClosed_biUnion fun m _ => isClosed_familySet D.isCurveFamily_curve m)
    (by
      rw [circleSet, inter_iUnion₂]
      exact (Set.toFinite _).biUnion fun m hm => D.finite_inter (Ne.symm hm))
    (hφ.isSplit l) k
  obtain ⟨π, hπ⟩ := exists_loop_jumps_second D.isOfType hd (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) (fun k => (D.curve_isSmoothEmbedding j k).isEmbedding)
    (fun k => (D.curve_isSmoothEmbedding l k).isEmbedding) y.2 hspan A
  obtain ⟨e, he⟩ := exists_isDomain π
  have hP' : IsPeriodicDomain univ (circleSet (D.curve j)) (circleSet (D.curve l)) (range D.w)
      fun p => e p - e (D.w m) := he.isPeriodicDomain_sub_const
    (D.isCurveFamily_curve j).isClosed_range (D.isCurveFamily_curve l).isClosed_range (by
      rintro _ ⟨n, rfl⟩
      rw [Subsingleton.elim n m])
  have hjump : ∀ k θ, D.curve l k (Circle.exp θ) ∉ circleSet (D.curve i) ∪ circleSet (D.curve j) →
      HasJump (φ + -fun p => e p - e (D.w m)) (D.curve l k) θ 0 := fun k θ h => by
    have h₁ := hA k θ fun h' => by
      obtain ⟨a, ha, h'⟩ := mem_iUnion₂.1 h'
      rcases hall a with rfl | rfl | rfl
      exacts [h (Or.inl h'), h (Or.inr h'), ha rfl]
    have h₂ := hπ e he k θ fun n hn => h (Or.inr (mem_iUnion.2 ⟨n, hn⟩))
    have h₃ := h₁.sub (h₂.sub (hasJump_const (e (D.w m))))
    rw [sub_zero, sub_self] at h₃
    rwa [← sub_eq_add_neg]
  obtain ⟨P, hP, hPφ⟩ := exists_isPeriodicDomain_of_hasJump_zero hij hjl hil hall
    (fun a => SpinAdmissible.isPeriodicDomain_add (hφ a)
      ((D.isMultiPeriodicDomain_of_pair hjl hP').neg a)) hjump
  refine ⟨P, _, hP, hP', fun p hp => ?_⟩
  rw [hPφ p hp, Pi.neg_apply]
  ring

end FurtherProofs.FloerNaturality
