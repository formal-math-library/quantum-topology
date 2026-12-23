/-
Families of maps which are local diffeomorphisms along a compact set.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Families embedding a neighbourhood of a compact set

A smooth family of maps, each injective on a compact set and with bijective differential there,
embeds one neighbourhood of the set uniformly in the parameter.

## Main results

* `HandleCalculus.Wall.exists_open_injOn_family`: the uniform neighbourhood.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [BoundarylessManifold I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  {F : ℝ × X → Y} {O : Set (ℝ × X)}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ X]
  [BoundarylessManifold I X] [IsManifold J ∞ Y] in
/-- The differential of a family with its parameter, in the two directions. -/
theorem mfderiv_withParam (hO : IsOpen O) (hF : ContMDiffOn (𝓘(ℝ).prod I) J ∞ F O) {t : ℝ}
    {x : X} (hx : (t, x) ∈ O) (v : ℝ) (w : E) :
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) (fun p : ℝ × X => (p.1, F p)) (t, x) (v, w) =
      ((v, mfderiv (𝓘(ℝ).prod I) J F (t, x) (v, (0 : E)) +
        mfderiv I J (fun y => F (t, y)) x w) : ℝ × E') := by
  have hd : MDifferentiableAt (𝓘(ℝ).prod I) J F (t, x) :=
    (hF.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [mfderiv_prodMk mdifferentiableAt_fst hd, mfderiv_fst]
  refine Prod.ext rfl ?_
  show mfderiv (𝓘(ℝ).prod I) J F (t, x) (v, w) =
    mfderiv (𝓘(ℝ).prod I) J F (t, x) (v, (0 : E)) + mfderiv I J (fun y => F (t, y)) x w
  have h1 := mfderiv_prod_eq_add_apply (v := (v, w)) hd
  have h2 := mfderiv_prod_eq_add_apply (v := (v, (0 : E))) hd
  refine h1.trans (congrArg₂ (· + ·) (h2.trans ?_).symm rfl)
  exact (congrArg₂ (· + ·) rfl (map_zero _)).trans (add_zero _)

/-- **Uniform neighbourhoods.**  A smooth family of maps, each injective on a compact set and
with bijective differential at its points, is injective with injective differential on one open
neighbourhood of the set, for all parameters in the unit interval. -/
theorem exists_open_injOn_family [T2Space Y] (hO : IsOpen O)
    (hF : ContMDiffOn (𝓘(ℝ).prod I) J ∞ F O) {K : Set X} (hK : IsCompact K)
    (hKO : Icc (0 : ℝ) 1 ×ˢ K ⊆ O) (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun x => F (t, x)) K)
    (hbij : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, Bijective (mfderiv I J (fun y => F (t, y)) x)) :
    ∃ N : Set X, IsOpen N ∧ K ⊆ N ∧ Icc (0 : ℝ) 1 ×ˢ N ⊆ O ∧
      ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun x => F (t, x)) N ∧
        ∀ x ∈ N, Injective (mfderiv I J (fun y => F (t, y)) x) := by
  set G : ℝ × X → ℝ × Y := fun p => (p.1, F p) with hGdef
  have hG : ∀ p ∈ O, ContMDiffAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) ∞ G p := fun p hp =>
    contMDiffAt_fst.prodMk (hF.contMDiffAt (hO.mem_nhds hp))
  have hld : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ K,
      IsLocalDiffeomorphAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) ∞ G p := by
    rintro ⟨t, x⟩ hp
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hO.mem_nhds (hKO hp)) hG) ⟨?_, ?_⟩
    · rintro ⟨v, w⟩ ⟨v', w'⟩ h
      have h0 := ((mfderiv_withParam hO hF (hKO hp) v w).symm.trans h).trans
        (mfderiv_withParam hO hF (hKO hp) v' w')
      have h1 : v = v' := congrArg Prod.fst h0
      subst h1
      have h3 : ∀ a b c : E', a + b = a + c → b = c := fun a b c h => add_left_cancel h
      exact Prod.ext rfl ((hbij t hp.1 x hp.2).1 (h3 _ _ _ (congrArg Prod.snd h0)))
    · rintro ⟨v, y⟩
      obtain ⟨a, ha⟩ : ∃ a : E', mfderiv (𝓘(ℝ).prod I) J F (t, x) (v, (0 : E)) = a := ⟨_, rfl⟩
      obtain ⟨w, hw⟩ := (hbij t hp.1 x hp.2).2 (show E' from (show E' from y) - a)
      refine ⟨(v, w), (mfderiv_withParam hO hF (hKO hp) v w).trans (Prod.ext rfl ?_)⟩
      exact (congrArg₂ (fun p q : E' => p + q) ha hw).trans (add_sub_cancel a _)
  have hGK : InjOn G (Icc (0 : ℝ) 1 ×ˢ K) := by
    rintro ⟨t, x⟩ hx ⟨t', y⟩ hy h
    obtain rfl : t = t' := congrArg Prod.fst h
    exact Prod.ext rfl (hinj t hx.1 hx.2 hy.2 (congrArg Prod.snd h))
  obtain ⟨U, hU, hUinj⟩ := hGK.exists_mem_nhdsSet (isCompact_Icc.prod hK)
    (fun p hp => (hld p hp).contMDiffAt.continuousAt) fun p hp => (hld p hp).exists_injOn
  set P : Set (ℝ × X) :=
    interior {p | p ∈ O ∧ p ∈ U ∧ Injective (mfderiv I J (fun y => F (p.1, y)) p.2)} with hPdef
  have hP : Icc (0 : ℝ) 1 ×ˢ K ⊆ P := fun p hp => by
    rw [hPdef, mem_interior_iff_mem_nhds]
    obtain ⟨Φ, hpΦ, hΦ⟩ := hld p hp
    filter_upwards [hO.mem_nhds (hKO hp), mem_nhdsSet_iff_forall.1 hU p hp,
      Φ.open_source.mem_nhds hpΦ] with q hqO hqU hqΦ
    refine ⟨hqO, hqU, fun w w' h => ?_⟩
    have hq : IsLocalDiffeomorphAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) ∞ G q := ⟨Φ, hqΦ, hΦ⟩
    have h2 : mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) G q ((0 : ℝ), w) =
        mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) G q ((0 : ℝ), w') := by
      rw [hGdef]
      exact ((mfderiv_withParam hO hF (t := q.1) (x := q.2) hqO 0 w).trans
        (by rw [h])).trans (mfderiv_withParam hO hF (t := q.1) (x := q.2) hqO 0 w').symm
    exact congrArg Prod.snd ((hq.mfderivToContinuousLinearEquiv (by simp)).injective h2)
  obtain ⟨U', N, -, hN, hI, hKN, hUN⟩ := generalized_tube_lemma isCompact_Icc hK isOpen_interior hP
  refine ⟨N, hN, hKN, fun p hp => (interior_subset (hUN ⟨hI hp.1, hp.2⟩)).1,
    fun t ht => ⟨fun x hx y hy h => ?_, fun x hx => ?_⟩⟩
  · exact congrArg Prod.snd (hUinj (interior_subset (hUN (mk_mem_prod (hI ht) hx))).2.1
      (interior_subset (hUN (mk_mem_prod (hI ht) hy))).2.1 (Prod.ext rfl h))
  · exact (interior_subset (hUN (mk_mem_prod (hI ht) hx))).2.2

end HandleCalculus.Wall
