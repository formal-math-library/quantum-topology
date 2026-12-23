import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.PictureVector
import Canon.Lemmas.Links2.Proofs.PetalPath.State
import Canon.Lemmas.Skein.StripGraph.Final
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PathVectors
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceModel

/-!
# Skeins of coloured paths with petals

The official skein of a coloured banded graph, `Skein.StripGraph.IsColouredSkein`, lies in the skein
module of the thickened surface.  The proofs compute in the skein space of the standard handlebody
with the vectors `Canon.BHMVPlanar.petalPathVector` of coloured paths, which are defined by forks in
the Temperley–Lieb category.  They are the official skeins of the path with petals
`Published2.Links.PetalPath.graph`, for every genus and every coloured path.

## Main definitions

* `Published2.Links.PetalPath.colours`: the colours of the edges that a coloured path gives.

## Main results

* `Published2.Links.PetalPath.existsUnique_isColouredSkein`: the coloured graph has exactly one
  official skein.
* `Published2.Links.PetalPath.transferVector_eq_petalPathVector`: in the standard handlebody this
  skein is the vector of the coloured path.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function

namespace Published2.Links.PetalPath

open Canon (PlanarMatching)
open Canon.PlanarMatching (petalSize)
open Canon.BHMVPlanar (planarRegion ColouredPath petalPathVector rowVector transferVector)
open Canon.TL (StableTangle stableStrands truncatedCG)

variable {K : Type*} [Field K] {δ : K} {g : ℕ}

/-- With the idempotents on the edges the bundles are joined by forks. -/
theorem pathWith_projection {q : Kˣ} {k : ℕ} (hδ : δ = -Canon.qInt q 2)
    (hq : ∀ d : ℕ, 0 < d → d < k + 2 → Canon.qInt q d ≠ 0) {p b : ℕ → ℕ} (h0 : p 0 = 0)
    (hv : ∀ t < 2 * g, truncatedCG k (p t) (b t) (p (t + 1)) = 1)
    {x : Fin (2 * g + 1 + 2 * g) → StableTangle δ}
    (hp : ∀ t : Fin (2 * g + 1), x (Fin.castAdd _ t) = (stableStrands δ).projection q (p t))
    (hb : ∀ t : Fin (2 * g), x (Fin.natAdd _ t) = (stableStrands δ).projection q (b t)) :
    ∀ (t : ℕ) (ht : t ≤ 2 * g), pathWith δ p b x t ht * (stableStrands δ).projection q (p t) =
      (stableStrands δ).forkPath q b p t
  | 0, _ => by
    rw [h0, Canon.StrandShift.projection_zero, mul_one]
    rfl
  | t + 1, ht => by
    obtain ⟨i, j, l, hi, hj, hl, hk⟩ := Canon.TL.exists_vertex (hv t ht)
    have hP : (stableStrands δ).projection q (p t) * (stableStrands δ).projection q (p t) =
        (stableStrands δ).projection q (p t) :=
      (stableStrands δ).projection_mul_self hδ hq (by omega)
    rw [Canon.StrandShift.forkPath, ← pathWith_projection hδ hq h0 hv hp hb t (by omega), pathWith,
      hp, hb, Canon.StrandShift.forkOf_eq q _ hi hj hl, Canon.StrandShift.fork_eq q _ hi hj hl,
      Canon.EdgeTree.forkState, show (p t + p (t + 1) - b t) / 2 = i by omega,
      show (p t + b t - p (t + 1)) / 2 = j by omega]
    simp only [← mul_assoc]
    rw [mul_assoc _ (Canon.StrandShift.projection q _ (p t))
      (Canon.StrandShift.projection q _ (p t)), hP]

/-- The step of the path to which an edge belongs. -/
def step (g : ℕ) : Fin (2 * g + 1 + 2 * g) → ℕ := Fin.addCases (fun t => t) fun t => t

variable (p b : ℕ → ℕ) (x : Fin (2 * g + 1 + 2 * g) → StableTangle δ)

/-- The joined bundles do not see the later edges and are linear in each of the earlier ones. -/
theorem pathWith_update (e : Fin (2 * g + 1 + 2 * g)) : ∀ (t : ℕ) (ht : t ≤ 2 * g),
    (t ≤ step g e → ∀ u, pathWith δ p b (update x e u) t ht = pathWith δ p b x t ht) ∧
    (step g e < t → ∃ Λ : StableTangle δ →ₗ[K] StableTangle δ,
      ∀ u, pathWith δ p b (update x e u) t ht = Λ u)
  | 0, _ => ⟨fun _ _ => rfl, fun h => absurd h (Nat.not_lt_zero _)⟩
  | t + 1, ht => by
    have ht' : t < 2 * g + 1 := by omega
    obtain ⟨h1, h2⟩ := pathWith_update e t (by omega)
    have hne : step g e ≠ t → Fin.castAdd (2 * g) ⟨t, ht'⟩ ≠ e ∧ Fin.natAdd _ ⟨t, ht⟩ ≠ e := by
      refine fun h => ⟨?_, ?_⟩ <;> rintro rfl
      exacts [h (by rw [step, Fin.addCases_left]), h (by rw [step, Fin.addCases_right])]
    refine ⟨fun h u => ?_, fun h => ?_⟩
    · obtain ⟨h3, h4⟩ := hne (by omega)
      rw [pathWith, pathWith, h1 (by omega), update_of_ne h3, update_of_ne h4]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · obtain ⟨Λ, hΛ⟩ := h2 h
      obtain ⟨h3, h4⟩ := hne h.ne
      refine ⟨LinearMap.mulRight K (Canon.EdgeTree.forkState δ (p t) (b t) (p (t + 1))) ∘ₗ
        LinearMap.mulRight K ((stableStrands δ).sh (p t) (x (Fin.natAdd _ ⟨t, ht⟩))) ∘ₗ
        LinearMap.mulRight K (x (Fin.castAdd _ ⟨t, ht'⟩)) ∘ₗ Λ, fun u => ?_⟩
      rw [pathWith, hΛ, update_of_ne h3, update_of_ne h4]
      rfl
    · have hne' : ∀ (i : Fin (2 * g + 1)) (j : Fin (2 * g)), Fin.castAdd _ i ≠ Fin.natAdd _ j :=
        fun i j e => by
          have := congrArg Fin.val e
          rw [Fin.val_castAdd, Fin.val_natAdd] at this
          omega
      specialize h1 h.ge
      induction e using Fin.addCases with
      | left s =>
        rw [step, Fin.addCases_left] at h
        obtain rfl : s = ⟨t, ht'⟩ := Fin.ext h
        refine ⟨LinearMap.mulRight K (Canon.EdgeTree.forkState δ (p t) (b t) (p (t + 1))) ∘ₗ
          LinearMap.mulRight K ((stableStrands δ).sh (p t) (x (Fin.natAdd _ ⟨t, ht⟩))) ∘ₗ
          LinearMap.mulLeft K (pathWith δ p b x t (by omega)), fun u => ?_⟩
        rw [pathWith, h1, update_self, update_of_ne (hne' _ _).symm]
        rfl
      | right s =>
        rw [step, Fin.addCases_right] at h
        obtain rfl : s = ⟨t, ht⟩ := Fin.ext h
        refine ⟨LinearMap.mulRight K (Canon.EdgeTree.forkState δ (p t) (b t) (p (t + 1))) ∘ₗ
          LinearMap.mulLeft K (pathWith δ p b x t (by omega) * x (Fin.castAdd _ ⟨t, ht'⟩)) ∘ₗ
          ((stableStrands δ).sh (p t)).toLinearMap, fun u => ?_⟩
        rw [pathWith, h1, update_self, update_of_ne (hne' _ _)]
        rfl

/-- **The sum of the states.**  Combinations of stable tangles on the edges come out of the joined
bundles, if the last edge has the colour zero. -/
theorem sum_smul_pathWith {ι : Fin (2 * g + 1 + 2 * g) → Type*} [∀ e, Fintype (ι e)]
    (c : ∀ e, ι e → K) (y : ∀ e, ι e → StableTangle δ)
    (hy : ∀ i, y (Fin.castAdd _ (Fin.last _)) i = 1)
    (hc : ∑ i, c (Fin.castAdd _ (Fin.last _)) i • y (Fin.castAdd _ (Fin.last _)) i = 1) :
    ∑ D : ∀ e, ι e, (∏ e, c e (D e)) • pathWith δ p b (fun e => y e (D e)) (2 * g) le_rfl =
      pathWith δ p b (fun e => ∑ i, c e i • y e i) (2 * g) le_rfl := by
  classical
  set l : Fin (2 * g + 1 + 2 * g) := Fin.castAdd _ (Fin.last _)
  let T : (Fin (2 * g + 1 + 2 * g) → StableTangle δ) → StableTangle δ := fun x =>
    pathWith δ p b x (2 * g) le_rfl * x l
  have hT : ∀ [DecidableEq (Fin (2 * g + 1 + 2 * g))] x e,
      ∃ Λ : StableTangle δ →ₗ[K] StableTangle δ, ∀ u, T (update x e u) = Λ u := by
    intro inst x e
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin _)
    obtain ⟨h1, h2⟩ := pathWith_update p b x e (2 * g) le_rfl
    rcases eq_or_ne e l with rfl | he
    · refine ⟨LinearMap.mulLeft K (pathWith δ p b x (2 * g) le_rfl), fun u => ?_⟩
      simp only [T]
      rw [h1 (by rw [step, Fin.addCases_left, Fin.val_last]), update_self]
      rfl
    · have hs : step g e < 2 * g := by
        induction e using Fin.addCases with
        | left s =>
          rw [step, Fin.addCases_left]
          exact Fin.val_lt_last fun h => he (h ▸ rfl)
        | right s =>
          rw [step, Fin.addCases_right]
          exact s.isLt
      obtain ⟨Λ, hΛ⟩ := h2 hs
      refine ⟨LinearMap.mulRight K (x l) ∘ₗ Λ, fun u => ?_⟩
      simp only [T]
      rw [hΛ, update_of_ne he.symm]
      rfl
  let F : MultilinearMap K (fun _ : Fin (2 * g + 1 + 2 * g) => StableTangle δ) (StableTangle δ) :=
    { toFun := T
      map_update_add' := fun x e u v => by
        obtain ⟨Λ, hΛ⟩ := hT x e
        simp only [hΛ, map_add]
      map_update_smul' := fun x e a u => by
        obtain ⟨Λ, hΛ⟩ := hT x e
        simp only [hΛ, map_smul] }
  have hlin := F.map_sum (g := fun e i => c e i • y e i)
  simp only [F.map_smul_univ] at hlin
  simp only [hy] at hc
  simpa [F, T, hy, hc, l] using hlin.symm

/-! ### The vector -/

variable {k m : ℕ}

/-- The colours of the edges of the graph that a coloured path gives. -/
def colours (x : ColouredPath k m g) : Fin (2 * g + 1 + 2 * g) → ℕ :=
  Fin.addCases (fun t => x.colours t) fun t => x.bundles t

theorem colours_castAdd (x : ColouredPath k m g) (t : Fin (2 * g + 1)) :
    colours x (Fin.castAdd _ t) = x.colours t := by
  rw [colours, Fin.addCases_left]

theorem colours_natAdd (x : ColouredPath k m g) (t : Fin (2 * g)) :
    colours x (Fin.natAdd _ t) = x.bundles t := by
  rw [colours, Fin.addCases_right]

/-- The colours of a coloured path are at most the level. -/
theorem colours_le (x : ColouredPath k m g) (e : Fin (2 * g + 1 + 2 * g)) : colours x e ≤ k := by
  induction e using Fin.addCases with
  | left t =>
    rw [colours_castAdd]
    rcases eq_or_ne (t : ℕ) (2 * g) with h | h
    · rw [h, x.colours_two_mul_self]
      exact Nat.zero_le _
    · obtain ⟨i, j, l, hi, hj, hl, hk⟩ :=
        Canon.TL.exists_vertex (x.truncatedCG_colours (t := t) (by omega))
      omega
  | right t =>
    rw [colours_natAdd]
    obtain ⟨i, j, l, hi, hj, hl, hk⟩ := Canon.TL.exists_vertex (x.truncatedCG_colours t.isLt)
    omega

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- The graph coloured by a coloured path has exactly one skein. -/
theorem existsUnique_isColouredSkein (o : Manifold.Orientation (𝓡 2) F)
    (ψ : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ planarRegion g) (hg : 1 ≤ g) (A : ℂˣ) (x : ColouredPath k m g) :
    ∃! y, (graph ψ hg).IsColouredSkein o A (colours x) y := by
  have key : ∀ v, (∀ h ∈ (graph ψ hg).halfEdges v,
      2 * colours x h.1 ≤ ∑ h' ∈ (graph ψ hg).halfEdges v, colours x h'.1) ∧
      Even (∑ h ∈ (graph ψ hg).halfEdges v, colours x h.1) := fun v => by
    induction v using Fin.addCases with
    | left t =>
      obtain ⟨t, ht⟩ := t
      by_cases h : t = 0 ∨ t = 2 * g + 1
      · have h0 := fun q => colour_eq_zero_of_mem_halfEdges (hg := hg) (ψ := ψ) (q := q)
          (colours_castAdd x) x.colours_zero x.colours_two_mul_self (ht := ht) h
        rw [Finset.sum_eq_zero h0]
        exact ⟨fun q hq => by rw [h0 q hq, mul_zero], Even.zero⟩
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_or.1 h).1
        have ht' : t + 1 ≤ 2 * g := by omega
        have hs : (graph ψ hg).halfEdges (Fin.castAdd g ⟨t + 1, ht⟩) =
            {(Fin.castAdd _ ⟨t + 1, by omega⟩, true), (Fin.castAdd _ ⟨t, by omega⟩, false),
              (Fin.natAdd _ ⟨t, ht'⟩, false)} := by
          ext q
          rw [mem_halfEdges_castAdd ψ hg ht']
          simp only [Finset.mem_insert, Finset.mem_singleton]
        have hsum : ∑ h ∈ (graph ψ hg).halfEdges (Fin.castAdd g ⟨t + 1, ht⟩), colours x h.1 =
            x.colours (t + 1) + (x.colours t + x.bundles t) := by
          rw [hs, Finset.sum_insert (by simp), Finset.sum_pair (by simp), colours_castAdd,
            colours_castAdd, colours_natAdd]
        obtain ⟨i, j, l, hi, hj, hl, -⟩ := Canon.TL.exists_vertex (x.truncatedCG_colours ht')
        refine ⟨fun q hq => ?_, hsum ▸ ⟨i + j + l, by omega⟩⟩
        rw [hsum]
        rcases (mem_halfEdges_castAdd ψ hg ht').1 hq with rfl | rfl | rfl
        · rw [colours_castAdd]
          simp only
          omega
        · rw [colours_castAdd]
          simp only
          omega
        · rw [colours_natAdd]
          simp only
          omega
    | right j =>
      have hs : (graph ψ hg).halfEdges (Fin.natAdd (2 * g + 2) j) =
          {(Fin.natAdd _ ⟨2 * j, by omega⟩, true), (Fin.natAdd _ ⟨2 * j + 1, by omega⟩, true)} := by
        ext q
        rw [mem_halfEdges_natAdd]
        simp only [Finset.mem_insert, Finset.mem_singleton]
      have hsum : ∑ h ∈ (graph ψ hg).halfEdges (Fin.natAdd (2 * g + 2) j), colours x h.1 =
          (x.1.1 j : ℕ) + x.1.1 j := by
        rw [hs, Finset.sum_pair (by simp), colours_natAdd, colours_natAdd, (x.bundles_two_mul j).1,
          (x.bundles_two_mul j).2]
      refine ⟨fun q hq => ?_, hsum ▸ ⟨_, rfl⟩⟩
      rw [hsum]
      rcases (mem_halfEdges_natAdd ψ hg j).1 hq with rfl | rfl
      · rw [colours_natAdd, (x.bundles_two_mul j).1]
        omega
      · rw [colours_natAdd, (x.bundles_two_mul j).2]
        omega
  exact Skein.StripGraph.existsUnique_isColouredSkein _ o A _ (fun v => (key v).1)
    fun v => (key v).2

/-- **Skeins of paths with petals are the vectors of coloured paths.**  Let `ψ` be an orientation
preserving diffeomorphism of the oriented surface `F` onto the planar region with `g ≥ 1` holes.
Let `x` be a path of colours from zero to zero with coloured petals, admissible at the level `k`,
and let no quantum integer below `k + 2` vanish at `A ^ 2`.  Then the official skein of the path
with petals in `F`, its edges coloured by `x`, is carried by `ψ` to the vector `petalPathVector` of
`x` in the skein space of the standard handlebody. -/
theorem transferVector_eq_petalPathVector (o : Manifold.Orientation (𝓡 2) F)
    (ψ : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ planarRegion g)
    (hψ : Canon.IsOrientationPreserving o.toOther
      (Canon.Skein.Torus.planeManifoldOrientation.restrict (planarRegion g)) ψ)
    (hg : 1 ≤ g) {A : ℂˣ} {δ : ℂ} (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : δ ≠ 0)
    (hq : ∀ d : ℕ, 0 < d → d < k + 2 → Canon.qInt (A ^ 2) d ≠ 0) (x : ColouredPath k m g)
    {y : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ A}
    (hy : (graph ψ hg).IsColouredSkein o A (colours x) y) :
    transferVector ψ o hψ A y = petalPathVector A hδ0 x := by
  have hδq : δ = -Canon.qInt (A ^ 2) 2 := hδ.trans (Canon.BHMVPlanar.neg_qInt_sq_two A)
  have hψi : Injective fun x : F => (ψ x : ℝ × ℝ) := Subtype.val_injective.comp ψ.injective
  have hp := colours_castAdd x
  have hb := colours_natAdd x
  have hΔ : ∀ e, ∀ j : ℕ, j < colours x e → IsUnit ((Polynomial.Chebyshev.S ℂ j).eval δ) :=
    fun e j hj => by
      rw [show δ = -(((A ^ 2 : ℂˣ) : ℂ) + (((A ^ 2)⁻¹ : ℂˣ) : ℂ)) by rw [hδ]; simp,
        Canon.chebyshevS_eval_neg_eq_qInt]
      have := colours_le x e
      exact isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
        (hq (j + 1) (by omega) (by omega)))
  have hsum : ∀ e, ∑ E : TemperleyLiebB.Diagram (colours x e) (colours x e),
      (TemperleyLiebB.TL.basis ℂ δ (colours x e)).repr
        (TemperleyLiebB.jonesWenzl ℂ δ (colours x e)) E •
      Canon.TL.stableOf (Canon.TL.diagram δ (TemperleyLiebB.Diagram.toMatching E)) =
        (stableStrands δ).projection (A ^ 2) (colours x e) := fun e => by
    rw [Canon.TL.projection_stableStrands (A ^ 2) hδq, ← TemperleyLiebB.sum_repr_jonesWenzl (hΔ e),
      map_sum]
    simp only [map_smul]
  have hone : ∀ {n : ℕ}, n = 0 → ∀ E : TemperleyLiebB.Diagram n n,
      Canon.TL.stableOf (Canon.TL.diagram δ (TemperleyLiebB.Diagram.toMatching E)) = 1 := by
    rintro _ rfl E
    rw [show TemperleyLiebB.Diagram.toMatching E = PlanarMatching.id 0 from
      PlanarMatching.ext (funext fun z => z.elim Fin.elim0 Fin.elim0), Canon.TL.diagram_id,
      Canon.TL.stableOf_id]
  have hlast : colours x (Fin.castAdd _ (Fin.last _)) = 0 := (hp _).trans x.colours_two_mul_self
  have hforks : ∑ D : ∀ e, TemperleyLiebB.Diagram (colours x e) (colours x e),
      (∏ e, (TemperleyLiebB.TL.basis ℂ δ (colours x e)).repr
        (TemperleyLiebB.jonesWenzl ℂ δ (colours x e)) (D e)) •
      pathWith δ x.colours x.bundles (Canon.EdgeTree.edgeState δ (colours x) D) (2 * g) le_rfl =
        (stableStrands δ).forkPath (A ^ 2) x.bundles x.colours (2 * g) := by
    refine (sum_smul_pathWith (g := g) x.colours x.bundles
      (fun e E => (TemperleyLiebB.TL.basis ℂ δ (colours x e)).repr
        (TemperleyLiebB.jonesWenzl ℂ δ (colours x e)) E)
      (fun _ E => Canon.TL.stableOf (Canon.TL.diagram δ (TemperleyLiebB.Diagram.toMatching E)))
      (hone hlast) ((hsum _).trans (by
        rw [hlast, Canon.StrandShift.projection_zero]))).trans ?_
    simp only [hsum]
    rw [← pathWith_projection hδq hq x.colours_zero (fun t ht => x.truncatedCG_colours ht)
      (x := fun e => (stableStrands δ).projection (A ^ 2) (colours x e))
      (fun t => by rw [hp]) (fun t => by rw [hb]) (2 * g) le_rfl, x.colours_two_mul_self,
      Canon.StrandShift.projection_zero, mul_one]
  obtain ⟨LD, hLD, rfl⟩ := hy
  rw [map_sum]
  have hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := hδ.trans (by ring)
  subst hδA
  have hvec : ∀ D, transferVector ψ o hψ A
      (Skein.SkeinModule.mk (Skein.thickenedOrientation o) ℂ A (LD D)) =
        rowVector A hδ0 (fun j => (x.1.1 j : ℕ)) (pathWith _ x.colours x.bundles
          (Canon.EdgeTree.edgeState _ (colours x) D) (2 * g) le_rfl) := fun D => by
    obtain ⟨C, hC, hL⟩ := hLD D
    obtain ⟨M, c, hP, hstate⟩ := exists_isPetalPicture (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) hC hL
      hp hb x.colours_zero x.colours_two_mul_self x.bundles_two_mul
    rw [Canon.BHMVPlanar.transferVector_mk_of_isPetalPicture o ψ hψ hg A rfl hP
      (by rw [hL]; congr 1; exact (hψi.preimage_image C).symm), ← hstate]
    simp [rowVector, Canon.TL.stableClose_stableOf hδ0]
  simp only [map_smul, hvec]
  rw [petalPathVector, ← hforks]
  simp [rowVector]

end Published2.Links.PetalPath