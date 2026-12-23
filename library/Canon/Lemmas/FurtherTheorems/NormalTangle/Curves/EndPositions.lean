/-
The ends of a family of framed tangles.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Gluing
import Canon.Lemmas.TangleGeneral.SmoothGraph

/-!
# The ends of a family of framed tangles

## Main statements

* `FurtherTheorems.FramedCurves.IsFamily.exists_graph`: where its curves are vertical, a family is a
  smooth graph over the height and the time.
* `FurtherTheorems.FramedCurves.IsFamily.exists_positions`: the ends move smoothly.
-/

open Set Filter Topology HigherBord
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

variable {k : ℕ} {a b w : List Bool} {T : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ)}
  {f : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- A vector orthogonal to the standard basis at a point is vertical. -/
theorem eq_smul_up {e : EuclideanSpace ℝ (Fin (k + 2))} {s : Bool}
    (h : ∀ j, ⟪(signFrame s j : EuclideanSpace ℝ (Fin (k + 2))), e⟫ = 0) : e = e height • up k := by
  refine ext_coords (by simp [up]) ?_ fun j => ?_
  · have := h (Fin.last k)
    rw [signFrame_row, real_inner_smul_left, EuclideanSpace.inner_single_left] at this
    have h0 : (bif s then 1 else -1 : ℝ) ≠ 0 := by cases s <;> simp
    have h1 : e row = 0 := by simpa [h0] using this
    simp [h1, up, row, height, Fin.castSucc_ne_last]
  · have := h j.castSucc
    rw [signFrame_depth, EuclideanSpace.inner_single_left] at this
    have h1 : e (depth j) = 0 := by simpa using this
    simp [h1, up, depth, height, Fin.castSucc_ne_last]

/-- Strictly increasing finite sequences are determined by their values. -/
theorem eq_of_range_subset {n : ℕ} {r p : Fin n → ℝ} (hr : StrictMono r) (hp : StrictMono p)
    (h : range r ⊆ range p) : r = p := by
  refine (StrictMono.range_inj hr hp).1 ?_
  choose σ hσ using fun i => h (mem_range_self i)
  have hi : Function.Injective σ := fun i j hij => hr.injective (by rw [← hσ, ← hσ, hij])
  refine h.antisymm ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, rfl⟩ := Finite.surjective_of_injective hi i
  exact ⟨j, (hσ j).symm⟩

/-- Near a point where its curves are vertical a family is a smooth graph over the height and the
time. -/
theorem IsFamily.exists_graph (h : IsFamily a b T f) {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ}
    (hy : y ∈ T) {s : Bool} (hs : f y = signFrame s) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ)) (B : Set (ℝ × ℝ))
      (g : ℝ × ℝ → EuclideanSpace ℝ (Fin (k + 2)) × ℝ), IsOpen V ∧ y ∈ V ∧ IsOpen B ∧
      (y.1 height, y.2) ∈ B ∧ ContDiffOn ℝ ∞ g B ∧ g (y.1 height, y.2) = y ∧
      (∀ b ∈ B, g b ∈ T ∩ V ∧ ((g b).1 height, (g b).2) = b) ∧
      ∀ z ∈ T ∩ V, (z.1 height, z.2) ∈ B ∧ g (z.1 height, z.2) = z := by
  have hfr := h.framed _ hy
  obtain ⟨c, F, hc, hF, -, -⟩ := hfr.exists_localEquation
  let P : EuclideanSpace ℝ (Fin (k + 2)) × ℝ →L[ℝ] ℝ × ℝ :=
    ((EuclideanSpace.proj height).comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod
      (ContinuousLinearMap.snd ℝ _ ℝ)
  have hinj : Function.Injective ((fderiv ℝ F y).prod P) := by
    refine (injective_iff_map_eq_zero _).2 fun e he => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    obtain ⟨e, r⟩ := e
    obtain rfl : r = 0 := h4
    have h5 : e = e height • up k := eq_smul_up (s := s) fun j => by
      rw [← hs]
      exact hfr.inner_eq_zero j (hF.isTangent hy h1)
    rw [h5, show e height = 0 from h3, zero_smul]
    rfl
  refine TangleGeneral.exists_smoothGraph hF hy P ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f :=
      ((fderiv ℝ F y).prod P).toLinearMap) ?_).1 hinj⟩
  simpa using hc.symm

/-- **The ends move smoothly.** -/
theorem IsFamily.exists_positions (h : IsFamily a b T f) {s : Set ℝ}
    (hs : ∀ u, IsStandard {x | (x, u) ∈ T} (fun x => f (x, u)) s w) {t : ℝ} (ht : t ∈ interior s) :
    ∃ p : Fin w.length → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (p i)) ∧ (∀ u, StrictMono fun i => p i u) ∧
      ∀ u x, x height ∈ s → ((x, u) ∈ T ↔ ∃ i, x = place (p i u) (x height)) ∧
        ∀ i, x = place (p i u) (x height) → f (x, u) = signFrame (w.get i) := by
  choose l hl hp hx using hs
  have hlen : ∀ u, w.length = (l u).length := fun u => by rw [← hl u]; simp
  have hget : ∀ u i, ((l u).get (Fin.cast (hlen u) i)).2 = w.get i := fun u i => by
    simp [← hl u]
  let p : Fin w.length → ℝ → ℝ := fun i u => ((l u).get (i.cast (hlen u))).1
  have hmono : ∀ u, StrictMono fun i => p i u := fun u i j hij =>
    List.pairwise_iff_get.1 (hp u) _ _ hij
  have hspec : ∀ u x, x height ∈ s → ((x, u) ∈ T ↔ ∃ i, x = place (p i u) (x height)) ∧
        ∀ i, x = place (p i u) (x height) → f (x, u) = signFrame (w.get i) := fun u x hxs => by
    refine ⟨(hx u x hxs).1.trans ⟨?_, ?_⟩, fun i e => ?_⟩
    · rintro ⟨q, hq, e⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hq
      exact ⟨i.cast (hlen u).symm, e⟩
    · rintro ⟨i, e⟩
      exact ⟨_, List.get_mem _ _, e⟩
    · rw [← hget u]
      exact (hx u x hxs).2 _ (List.get_mem _ _) e
  refine ⟨p, fun i => contDiff_iff_contDiffAt.2 fun u₀ => ?_, hmono, hspec⟩
  have hts := interior_subset ht
  -- the sheet through one point
  have key : ∀ i, ∃ r : ℝ → ℝ, ContDiffAt ℝ ∞ r u₀ ∧ r u₀ = p i u₀ ∧
      ∀ᶠ u in 𝓝 u₀, r u ∈ range fun j => p j u := fun i => by
    have hyT : ((place (p i u₀) t, u₀) : EuclideanSpace ℝ (Fin (k + 2)) × ℝ) ∈ T :=
      (hspec u₀ _ (by simpa using hts)).1.2 ⟨i, by simp⟩
    obtain ⟨V, B, g, -, -, hB, hyB, hg, hgy, hgB, -⟩ :=
      h.exists_graph hyT ((hspec u₀ (place (p i u₀) t) (by simpa using hts)).2 i (by simp))
    rw [place_height] at hyB hgy
    have hin : ContDiff ℝ ∞ fun u : ℝ => (t, u) := contDiff_const.prodMk contDiff_id
    refine ⟨fun u => (g (t, u)).1 row, ?_, (congrArg (fun q => q.1 row) hgy).trans (by simp), ?_⟩
    · exact ((EuclideanSpace.proj row : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ).contDiff.comp
        contDiff_fst).contDiffAt.comp u₀ ((hg.contDiffAt (hB.mem_nhds hyB)).comp u₀ hin.contDiffAt)
    · filter_upwards [hin.continuous.continuousAt.preimage_mem_nhds (hB.mem_nhds hyB)] with u hu
      obtain ⟨⟨h1, -⟩, h2⟩ := hgB _ hu
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
      have h3' : (g (t, u)).1 height = t := h3
      have h4' : (g (t, u)).2 = u := h4
      obtain ⟨j, hj⟩ := (hspec u (g (t, u)).1 (by rw [h3']; exact hts)).1.1 (by
        rw [show ((g (t, u)).1, u) = g (t, u) from Prod.ext rfl h4'.symm]
        exact h1)
      exact ⟨j, by rw [hj]; simp⟩
  choose r hr hr0 hrp using key
  refine (hr i).congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ u in 𝓝 u₀, StrictMono fun i => r i u := by
    have h2 : ∀ᶠ u in 𝓝 u₀, ∀ q : {q : Fin w.length × Fin w.length // q.1 < q.2},
        r q.1.1 u < r q.1.2 u := eventually_all.2 fun q =>
      (hr q.1.1).continuousAt.eventually_lt (hr q.1.2).continuousAt (by
        rw [hr0, hr0]
        exact hmono u₀ q.2)
    filter_upwards [h2] with u hu i j hij using hu ⟨(i, j), hij⟩
  filter_upwards [h1, eventually_all.2 hrp] with u hu hu'
  exact (congrFun (eq_of_range_subset hu (hmono u) (range_subset_iff.2 hu')) i).symm

end FurtherTheorems.FramedCurves
