/-
Stable maps glued from converging polar maps converge.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.FibreTopology
import Canon.Lemmas.GromovWitten.VirtualClass.GluedDegree
import Canon.Lemmas.GromovWitten.VirtualClass.GluedIso
import Canon.Lemmas.GromovWitten.VirtualClass.GluedNear
import Canon.Lemmas.GromovWitten.VirtualClass.MarkedLimit
import Canon.Lemmas.GromovWitten.EllipticPsi.ExtendCoordinates
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.CoordinateImage
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ForgetNearlyWithin

/-!
# Limits of glued maps

Let stable maps be glued from polar maps `P a`, `Q a` along the circles over `|z| = 1`.  If the
polar maps tend to `P₀` and `Q₀`, then the stable maps tend to the one that is glued from these.
For the domains, marked by the points over three points of the circle, are stable curves near the
limit, and these marked points lie where the embeddings are exact.

## Main definitions

* `GromovWitten.joinedBranch`: the branches of a glued curve.

## Main results

* `GromovWitten.IsGlued.exists_isFibreCurve`: the domain of a glued stable map, marked by three
  fibres.
* `GromovWitten.tendsto_toModuli_of_isLimit`: convergence of glued stable maps.
-/

open Function Set OnePoint Metric Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff Pointwise

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {n : ℕ} {μ : Fin n → ℕ} {R : ℝ}

namespace PolarMap

/-- Nearness outside the discs of a coordinate system that is multiplied by a number. -/
theorem IsNearBy.of_scaled {P₀ P : PolarMap μ} {D₀ : Fin n → ℂ → P₀.curve.carrier}
    {D : Fin n → ℂ → P.curve.carrier}
    {z z' : Fin P₀.curve.nodes × Bool → OpenPartialHomeomorph P₀.curve.carrier ℂ} {κ r ε R' : ℝ}
    (hκ : 0 < κ) (hz : ∀ s v, (z' s).symm v = (z s).symm (κ * v)) (hR' : R' ≤ R)
    {h : P₀.curve.carrier → P.curve.carrier} (hh : P₀.IsNearBy P R D₀ D z (κ * r) ε h) :
    P₀.IsNearBy P R' D₀ D z' r ε h := by
  have hκ0 : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ.ne'
  have himg : ∀ s (T : Set ℂ), (z' s).symm '' T = (z s).symm '' ((κ : ℂ) • T) := fun s T => by
    rw [← image_smul, image_image]
    exact image_congr fun v _ => hz s v
  have hnorm : ‖(κ : ℂ)‖ = κ := by rw [Complex.norm_real, Real.norm_of_nonneg hκ.le]
  have hrim : ∀ s, rim (z' s) r = rim (z s) (κ * r) := fun s => by
    rw [rim, rim, himg, smul_sphere' hκ0, smul_zero, hnorm]
  have hcore : core z' r = core z (κ * r) := by
    ext x
    simp only [core, mem_ofPred, himg, _root_.smul_ball hκ0, smul_zero, hnorm]
  refine ⟨?_, fun i u hu => hh.2 i u (lt_of_lt_of_le hu hR')⟩
  have h1 := hh.1
  simp only [NodalCurve.IsNearlyWithinBy, core_sumElim_elim0, Sum.elim_inl, hrim, hcore,
    IsEmpty.forall_iff] at h1 ⊢
  exact h1

/-- **Coordinates for a limit.**  Polar maps tend to `P₀` in coordinates whose discs lie off the
roots over a smaller region. -/
theorem IsLimit.exists_coordinates {α : Type*} {l : Filter α} {P₀ : PolarMap μ}
    {D₀ : Fin n → ℂ → P₀.curve.carrier} {P : α → PolarMap μ}
    {D : ∀ a, Fin n → ℂ → (P a).curve.carrier} (h : IsLimit l R P₀ D₀ P D)
    (hD₀ : P₀.IsRoots R D₀) {R' : ℝ} (hR' : R' < R) :
    ∃ z, IsCoordinateSystem P₀.curve.branch z ∧
      (∀ s, ∀ x ∈ (z s).symm '' closedBall 0 1, sphereInv (P₀.toFun x) ∉ sphereDisc R') ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ε > 0, ∀ᶠ a in l, ∃ g, P₀.IsNearBy (P a) R' D₀ (D a) z r ε g := by
  obtain ⟨z, hz, hl⟩ := h
  set K : Set P₀.curve.carrier := {x | sphereInv (P₀.toFun x) ∈ (↑) '' closedBall (0 : ℂ) R'}
  have hK : IsCompact K := by
    have h1 := ((isCompact_closedBall (0 : ℂ) R').image continuous_coe).isClosed
    exact (h1.preimage (continuous_sphereInv.comp P₀.mdifferentiable.continuous)).isCompact
  have hKb : Disjoint K (range P₀.curve.branch) := Set.disjoint_right.2 fun x ⟨p, hp⟩ hx =>
    hD₀.toFun_branch p (hp ▸ image_mono (closedBall_subset_ball hR') hx)
  obtain ⟨κ, ⟨hκ, hκ1⟩, h2⟩ := hz.exists_subset_openCore hK hKb
  obtain ⟨z', hz', hzz⟩ := hz.exists_scaled hκ hκ1.le
  refine ⟨z', hz', ?_, ?_⟩
  · rintro s _ ⟨v, hv, rfl⟩ hR
    refine h2 (show _ ∈ K from image_mono ball_subset_closedBall hR) s ⟨κ * v, ?_, (hzz s v).symm⟩
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le]
    exact mul_le_of_le_one_right hκ.le (mem_closedBall_zero_iff.1 hv)
  · have ht : Tendsto (fun r => κ * r) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (tendsto_id.const_mul κ).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hκ hr
    filter_upwards [ht.eventually hl] with r hr ε hε
    filter_upwards [hr ε hε] with a ⟨g, hg⟩ using ⟨g, hg.of_scaled hκ hzz hR'.le⟩

end PolarMap

section Glued

variable {C : NodalCurve 0} {f : C.carrier → OnePoint ℂ} {P Q : PolarMap μ}
  {D : Fin n → ℂ → P.curve.carrier} {E : Fin n → ℂ → Q.curve.carrier}
  {j : P.curve.carrier → C.carrier} {k : Q.curve.carrier → C.carrier}

/-- The branch of a glued curve at a branch of one of its sides. -/
def joinedBranch (j : P.curve.carrier → C.carrier) (k : Q.curve.carrier → C.carrier)
    (s : (Fin P.curve.nodes ⊕ Fin Q.curve.nodes) × Bool) : C.carrier :=
  s.1.elim (fun l => j (P.curve.branch (l, s.2))) fun l => k (Q.curve.branch (l, s.2))

/-- The pairs of branches of a glued curve. -/
theorem IsGlued.nodePairs_eq_range (h : IsGlued f P Q R D E j k) :
    C.nodePairs = range fun l => s(joinedBranch j k (l, false), joinedBranch j k (l, true)) := by
  rw [h.nodePairs_eq]
  ext z
  constructor
  · rintro (⟨_, ⟨l, rfl⟩, rfl⟩ | ⟨_, ⟨l, rfl⟩, rfl⟩)
    exacts [⟨.inl l, rfl⟩, ⟨.inr l, rfl⟩]
  · rintro ⟨l | l, rfl⟩
    exacts [.inl ⟨_, ⟨l, rfl⟩, rfl⟩, .inr ⟨_, ⟨l, rfl⟩, rfl⟩]

/-- **Coordinates on a glued curve** at its branches, which are those of the sides, and at further
points where the two sides meet. -/
theorem IsGlued.exists_coordinates (hR : 1 < R) (h : IsGlued f P Q R D E j k)
    {z : Fin P.curve.nodes × Bool → OpenPartialHomeomorph P.curve.carrier ℂ}
    (hz : IsCoordinateSystem P.curve.branch z)
    (hzR : ∀ s, ∀ x ∈ (z s).symm '' closedBall 0 1, sphereInv (P.toFun x) ∉ sphereDisc R)
    {w : Fin Q.curve.nodes × Bool → OpenPartialHomeomorph Q.curve.carrier ℂ}
    (hw : IsCoordinateSystem Q.curve.branch w)
    (hwR : ∀ s, ∀ x ∈ (w s).symm '' closedBall 0 1, sphereInv (Q.toFun x) ∉ sphereDisc R)
    {m : ℕ} {x : Fin m → C.carrier} (hx : Injective x)
    (hxR : ∀ i, f (x i) ∈ sphereDisc R ∧ sphereInv (f (x i)) ∈ sphereDisc R) :
    ∃ c, IsCoordinateSystem (Sum.elim (joinedBranch j k) x) c ∧
      (∀ l b v, (c (.inl (.inl l, b))).symm v = j ((z (l, b)).symm v)) ∧
      ∀ l b v, (c (.inl (.inr l, b))).symm v = k ((w (l, b)).symm v) := by
  have hzP : ∀ s, (z s).symm '' closedBall 0 1 ⊆ {x | P.toFun x ∈ sphereDisc R} :=
    fun s x hx => (mem_sphereDisc_or hR _).resolve_right (hzR s x hx)
  have hwQ : ∀ s, (w s).symm '' closedBall 0 1 ⊆ {x | Q.toFun x ∈ sphereDisc R} :=
    fun s x hx => (mem_sphereDisc_or hR _).resolve_right (hwR s x hx)
  obtain ⟨c, hc, hcz⟩ := hz.exists_image (P.isOpen_preimage R) h.isLocalDiffeomorphAt_left
    h.bijOn_left.injOn hzP
  obtain ⟨c', hc', hcw⟩ := hw.exists_image (Q.isOpen_preimage R) h.isLocalDiffeomorphAt_right
    h.bijOn_right.injOn hwQ
  -- where the discs lie
  have h1 : ∀ s, ∀ y ∈ (c s).symm '' closedBall 0 1, sphereInv (f y) ∉ sphereDisc R := by
    rintro s _ ⟨v, hv, rfl⟩
    rw [hcz, h.apply_left _ (hzP s ⟨v, hv, rfl⟩)]
    exact hzR s _ ⟨v, hv, rfl⟩
  have h2 : ∀ s, ∀ y ∈ (c' s).symm '' closedBall 0 1, f y ∉ sphereDisc R := by
    rintro s _ ⟨v, hv, rfl⟩
    rw [hcw, h.apply_right _ (hwQ s ⟨v, hv, rfl⟩)]
    exact hwR s _ ⟨v, hv, rfl⟩
  have h12 : ∀ s t, Disjoint ((c s).symm '' closedBall 0 1) ((c' t).symm '' closedBall 0 1) :=
    fun s t => Set.disjoint_left.2 fun y hy hy' =>
      (mem_sphereDisc_or hR (f y)).elim (h2 t y hy') (h1 s y hy)
  let b : (Fin P.curve.nodes ⊕ Fin Q.curve.nodes) × Bool → OpenPartialHomeomorph C.carrier ℂ :=
    fun s => s.1.elim (fun l => c (l, s.2)) fun l => c' (l, s.2)
  have hb : IsCoordinateSystem (joinedBranch j k) b := by
    refine ⟨?_, ?_⟩
    · rintro ⟨l | l, s⟩
      exacts [hc.1 (l, s), hc'.1 (l, s)]
    · rintro ⟨l | l, s⟩ ⟨m | m, t⟩ hst
      · exact hc.2 fun h => hst (by simp_all)
      · exact h12 _ _
      · exact (h12 _ _).symm
      · exact hc'.2 fun h => hst (by simp_all)
  obtain ⟨a, ha⟩ := exists_isCoordinateSystem_sumElim hb hx (by
    rintro i ⟨l | l, s⟩ hi
    exacts [h1 _ _ hi (hxR i).2, h2 _ _ hi (hxR i).1])
  exact ⟨_, ha, fun l s v => hcz (l, s) v, fun l s v => hcw (l, s) v⟩

open FixedMaps

/-- The points with a parameter `u` that satisfies `u ^ μ i = t`, where `|t| = 1`, are different. -/
theorem IsGlued.eq_of_apply_eq (hR : 1 < R) (hD : P.IsRoots R D) (h : IsGlued f P Q R D E j k)
    {i i' : Fin n} {u u' : ℂ} (hu : u ∈ rootRing (μ i) R) (hu' : u' ∈ rootRing (μ i') R)
    (he : j (D i u) = j (D i' u')) : i = i' ∧ u = u' := by
  have h1 := h.bijOn_left.injOn ((hD.toFun_mem_iff hR hu.1).2 hu)
    ((hD.toFun_mem_iff hR hu'.1).2 hu') he
  obtain rfl : i = i' := by
    by_contra hne
    exact Set.disjoint_left.1 (hD.disjoint hne) ⟨u, hu.1, rfl⟩ ⟨u', hu'.1, h1.symm⟩
  exact ⟨rfl, hD.injOn i hu.1 hu'.1 h1⟩

/-- The points of the unit circle have their roots in every annulus. -/
theorem mem_rootRing_of_pow_eq {m : ℕ} (hR : 1 < R) {u t : ℂ} (ht : ‖t‖ = 1) (hm : m ≠ 0)
    (hu : u ^ m = t) : u ∈ rootRing m R := by
  have h1 : ‖u‖ ^ m = 1 := by rw [← norm_pow, hu, ht]
  refine ⟨by rwa [mem_rootDisc, h1], by rwa [mem_rootDisc, norm_inv, inv_pow, h1, inv_one], ?_⟩
  rintro rfl
  rw [zero_pow hm] at hu
  rw [← hu, norm_zero] at ht
  exact zero_ne_one ht

/-- **The fibres of a glued stable map** over three points of the unit circle, numbered by the roots
of these points, make its domain a stable curve. -/
theorem IsGlued.exists_isFibreCurve {g d : ℕ} {F : StableMap g 0 d}
    {j : P.curve.carrier → F.curve.carrier} {k : Q.curve.carrier → F.curve.carrier} (hR : 1 < R)
    (hD : P.IsRoots R D) (hE : Q.IsRoots R E) (h : IsGlued F.toFun P Q R D E j k)
    {t : Fin 3 → ℂ} (ht : ∀ i, ‖t i‖ = 1) (hti : Injective t)
    (σ : ∀ i, Fin d ≃ Σ l, {u : ℂ // u ^ μ l = t i}) :
    ∃ (C : StableNodalCurve g (0 + 3 * d))
      (e : RiemannSurface.Biholomorph C.carrier F.curve.carrier),
      F.IsFibreCurve (fun i => sphereInv (t i)) C ∧
        Sym2.map e.toEquiv '' C.nodePairs = F.curve.nodePairs ∧
          ∀ i l, e.toEquiv (C.mark (Fin.natAdd 0 (finProdFinEquiv (i, l)))) =
            j (D (σ i l).1 (σ i l).2) := by
  have hu : ∀ i l, ((σ i l).2 : ℂ) ∈ rootRing (μ (σ i l).1) R := fun i l =>
    mem_rootRing_of_pow_eq hR (ht i) (hD.pos hR _).ne' (σ i l).2.2
  have hq : Injective fun i => sphereInv (t i : OnePoint ℂ) := fun i i' hi =>
    hti (OnePoint.coe_injective (sphereInvHomeomorph.injective hi))
  have htR : ∀ i, ‖t i‖ < R := fun i => (ht i).trans_lt hR
  let x : Fin 3 × Fin d → F.curve.carrier := fun s => j (D (σ s.1 s.2).1 (σ s.1 s.2).2)
  have hx : Injective x := fun s s' hs => by
    obtain ⟨i, l⟩ := s
    obtain ⟨i', l'⟩ := s'
    obtain ⟨h1, h2⟩ := h.eq_of_apply_eq hR hD (hu i l) (hu i' l') hs
    obtain rfl : i = i' := hti (by rw [← (σ i l).2.2, ← (σ i' l').2.2, h2, h1])
    rw [(σ i).injective (Sigma.ext h1 ((Subtype.heq_iff_coe_eq fun u => by rw [h1]).2 h2))]
  have hxs : ∀ s, x s ∉ F.curve.specialSet := fun s hs => by
    have hs' : x s ∈ F.curve.branchSet := by simpa [NodalCurve.specialSet] using hs
    have hus := hu s.1 s.2
    obtain ⟨b, hb⟩ := (h.apply_mem_branchSet_iff hR hD hE ((hD.toFun_mem_iff hR hus.1).2 hus)).1 hs'
    refine hD.toFun_branch b ?_
    rw [hb, hD.toFun_apply _ _ hus.1, sphereInv_sphereInv]
    exact coe_pow_mem_sphereDisc.2 hus.1
  have hxq : ∀ i, F.toFun ⁻¹' {sphereInv (t i : OnePoint ℂ)} = range fun l => x (i, l) := by
    intro i
    have hti0 : t i ≠ 0 := norm_ne_zero_iff.1 (by rw [ht]; exact one_ne_zero)
    have htR' : sphereInv (t i : OnePoint ℂ) ∈ sphereDisc R := by
      rwa [sphereInv_coe_of_ne hti0, coe_mem_sphereDisc, norm_inv, ht, inv_one]
    rw [h.preimage_eq htR', hD.preimage_eq (htR i)]
    ext y
    simp only [image_iUnion, mem_iUnion, mem_image, mem_ofPred, mem_range]
    constructor
    · rintro ⟨l, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨(σ i).symm ⟨l, u, hu⟩, congrArg
        (fun s : Σ l, {u : ℂ // u ^ μ l = t i} => j (D s.1 s.2))
          ((σ i).apply_symm_apply ⟨l, u, hu⟩)⟩
    · rintro ⟨l, rfl⟩
      exact ⟨_, _, ⟨_, (σ i l).2.2, rfl⟩, rfl⟩
  obtain ⟨C, e, hn, -, hm⟩ := F.exists_fibreCurve hq hx hxs hxq
  refine ⟨C, e, ⟨e, hn, fun i => i.elim0, fun i => ?_⟩, hn, fun i l => hm (i, l)⟩
  rw [hxq]
  exact congrArg range (funext fun l => (hm (i, l)).symm)

end Glued

open FixedMaps

/-- The roots of a number other than zero can be numbered. -/
theorem nonempty_equiv_roots (hμ : ∀ l, 0 < μ l) {t : ℂ} (ht : t ≠ 0) :
    Nonempty (Fin (∑ l, μ l) ≃ Σ l, {u : ℂ // u ^ μ l = t}) := by
  have hfin : ∀ l, Finite {u : ℂ // u ^ μ l = t} := fun l =>
    (finite_of_encard_eq_coe (encard_pow_eq (hμ l) ht)).to_subtype
  have hcard : ∀ l, Nat.card {u : ℂ // u ^ μ l = t} = μ l := fun l =>
    (Nat.card_coe_set_eq {u : ℂ | u ^ μ l = t}).trans (by rw [ncard, encard_pow_eq (hμ l) ht]; rfl)
  refine ⟨(Finite.equivFinOfCardEq ?_).symm⟩
  rw [Nat.card_sigma]
  exact Finset.sum_congr rfl fun l _ => hcard l

/-- A stable curve without its marked points is isomorphic to the domain of a map when a
biholomorphism respects the nodes. -/
theorem isMapIso_unmarked {g m : ℕ} {C : NodalCurve 0} {F : C.carrier → OnePoint ℂ}
    {B : StableNodalCurve g m} {e : RiemannSurface.Biholomorph B.carrier C.carrier}
    (he : Sym2.map e.toEquiv '' B.nodePairs = C.nodePairs) :
    IsMapIso (C' := (toNodalCurve B).unmarked) F (fun x => F (e.toEquiv x)) (biholSymm e) := by
  refine ⟨?_, fun x => congrArg F (e.toEquiv.apply_symm_apply x)⟩
  rw [← he, image_image]
  simp [biholSymm, Sym2.map_map, NodalCurve.nodePairs, StableNodalCurve.nodePairs]

/-- **Limits of glued maps.**  Stable maps that are glued from polar maps tend to the stable map
that is glued from the limits of these. -/
theorem tendsto_toModuli_of_isLimit {α : Type*} {l : Filter α} {g d : ℕ} (hd : 0 < d) (hR : 1 < R)
    {P₀ Q₀ : PolarMap μ} {D₀ : Fin n → ℂ → P₀.curve.carrier} {E₀ : Fin n → ℂ → Q₀.curve.carrier}
    {P Q : α → PolarMap μ} {D : ∀ a, Fin n → ℂ → (P a).curve.carrier}
    {E : ∀ a, Fin n → ℂ → (Q a).curve.carrier} (hP : PolarMap.IsLimit l R P₀ D₀ P D)
    (hQ : PolarMap.IsLimit l R Q₀ E₀ Q E) (hD₀ : P₀.IsRoots R D₀) (hE₀ : Q₀.IsRoots R E₀)
    (hD : ∀ᶠ a in l, (P a).IsRoots R (D a)) (hE : ∀ᶠ a in l, (Q a).IsRoots R (E a))
    {f₀ : StableMap g 0 d} {f : α → StableMap g 0 d}
    (h₀ : ∃ j k, IsGlued f₀.toFun P₀ Q₀ R D₀ E₀ j k)
    (h : ∀ᶠ a in l, ∃ j k, IsGlued (f a).toFun (P a) (Q a) R (D a) (E a) j k) :
    Tendsto (fun a => (f a).toModuli) l (𝓝 f₀.toModuli) := by
  obtain ⟨R', hR1, hR'⟩ := exists_between hR
  obtain ⟨z, hz, hzR, hzl⟩ := hP.exists_coordinates hD₀ hR'
  obtain ⟨w, hw, hwR, hwl⟩ := hQ.exists_coordinates hE₀ hR'
  obtain ⟨j₀, k₀, h₀⟩ := h₀
  obtain rfl := h₀.sum_eq hR hD₀ f₀.finite_ncard_ne
  -- three points of the unit circle and their roots
  obtain ⟨t, ht, hti⟩ : ∃ t : Fin 3 → ℂ, (∀ i, ‖t i‖ = 1) ∧ Injective t := by
    have h1 : (1 : ℂ) ≠ -1 := by norm_num
    have h2 : Complex.I ≠ 1 := fun h => by simpa using congrArg Complex.re h
    have h3 : Complex.I ≠ -1 := fun h => by simpa using congrArg Complex.re h
    refine ⟨![1, -1, Complex.I], fun i => by fin_cases i <;> simp, fun i i' h => ?_⟩
    fin_cases i <;> fin_cases i'
    exacts [rfl, (h1 h).elim, (h2 h.symm).elim, (h1 h.symm).elim, rfl, (h3 h.symm).elim,
      (h2 h).elim, (h3 h).elim, rfl]
  have ht0 : ∀ i, t i ≠ 0 := fun i => norm_ne_zero_iff.1 (by rw [ht]; exact one_ne_zero)
  let σ : ∀ i, Fin (∑ l, μ l) ≃ Σ l, {u : ℂ // u ^ μ l = t i} := fun i =>
    (nonempty_equiv_roots (hD₀.pos hR) (ht0 i)).some
  have hq : Injective fun i => sphereInv (t i : OnePoint ℂ) := fun i i' hi =>
    hti (OnePoint.coe_injective (sphereInvHomeomorph.injective hi))
  -- the marked domains
  obtain ⟨C₀, e₀, hC₀, hn₀, hm₀⟩ := h₀.exists_isFibreCurve hR hD₀ hE₀ ht hti σ
  have hC : ∀ a, ∃ C : StableNodalCurve g (0 + 3 * ∑ l, μ l), (P a).IsRoots R (D a) →
      (Q a).IsRoots R (E a) → (∃ j k, IsGlued (f a).toFun (P a) (Q a) R (D a) (E a) j k) →
        ∃ j k, IsGlued (f a).toFun (P a) (Q a) R (D a) (E a) j k ∧
          ∃ e : RiemannSurface.Biholomorph C.carrier (f a).curve.carrier,
            (f a).IsFibreCurve (fun i => sphereInv (t i)) C ∧
              Sym2.map e.toEquiv '' C.nodePairs = (f a).curve.nodePairs ∧
                ∀ i l, e.toEquiv (C.mark (Fin.natAdd 0 (finProdFinEquiv (i, l)))) =
                  j (D a (σ i l).1 (σ i l).2) := fun a => by
    by_cases ha : (P a).IsRoots R (D a) ∧ (Q a).IsRoots R (E a) ∧
      ∃ j k, IsGlued (f a).toFun (P a) (Q a) R (D a) (E a) j k
    · obtain ⟨hDa, hEa, j, k, ha⟩ := ha
      obtain ⟨C, h⟩ := ha.exists_isFibreCurve hR hDa hEa ht hti σ
      exact ⟨C, fun _ _ _ => ⟨j, k, ha, h⟩⟩
    · exact ⟨C₀, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ ha⟩
  choose C hC using hC
  refine StableMap.tendsto_toModuli hq hd hC₀ (D := C) ?_ ?_
  · filter_upwards [hD, hE, h] with a hDa hEa ha
    obtain ⟨-, -, -, -, he, -⟩ := hC a hDa hEa ha
    exact he
  have hnum : ∀ i : Fin (0 + 3 * ∑ l, μ l), ∃ a b, Fin.natAdd 0 (finProdFinEquiv (a, b)) = i := by
    intro i
    refine Fin.addCases (fun i => i.elim0) (fun i => ?_) i
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
    exact ⟨a, b, rfl⟩
  have hσ : ∀ i l, ((σ i l).2 : ℂ) ∈ rootRing (μ (σ i l).1) R' := fun i l =>
    mem_rootRing_of_pow_eq hR1 (ht i) (hD₀.pos hR _).ne' (σ i l).2.2
  -- coordinates on the limit
  have hD₀' := hD₀.mono hR'.le
  have hE₀' := hE₀.mono hR'.le
  have h₀' := (h₀.mono hR'.le).comp_isMapIso (isMapIso_unmarked hn₀)
  have hmark₀ : ∀ a b, C₀.mark (Fin.natAdd 0 (finProdFinEquiv (a, b))) =
      (biholSymm e₀).toEquiv (j₀ (D₀ (σ a b).1 (σ a b).2)) := fun a b => by
    rw [← hm₀ a b]
    exact (e₀.toEquiv.symm_apply_apply _).symm
  obtain ⟨c, hc, hcz, hcw⟩ := h₀'.exists_coordinates hR1 hz hzR hw hwR C₀.injective_mark fun i => by
    obtain ⟨a, b, rfl⟩ := hnum i
    have h1 := (hD₀'.toFun_mem_iff hR1 (hσ a b).1).2 (hσ a b)
    rw [hm₀ a b, h₀.apply_left _ (image_mono (ball_subset_ball hR'.le) h1)]
    refine ⟨h1, ?_⟩
    rw [hD₀.toFun_apply _ _ ((hσ a b).1.trans hR'), sphereInv_sphereInv]
    exact coe_pow_mem_sphereDisc.2 (hσ a b).1
  obtain ⟨c₁, hc₁, hren⟩ := exists_renamed_coordinates hc hc.injective (biholRefl C₀.carrier)
    (q := Sum.elim (toNodalCurve C₀).branch C₀.mark) (specialPoint_injective C₀)
    h₀'.nodePairs_eq_range fun i => rfl
  refine tendsto_map'_iff.1 (tendsto_mk_of_isNearlyWithin C₀ c₁ hc₁ (l.map C)
    fun r hr ε hε => eventually_map.2 ?_)
  obtain ⟨r₀, ⟨hrz, hrw⟩, hr₀⟩ := ((hzl.and hwl).and (Ioc_mem_nhdsGT hr.1)).exists
  filter_upwards [hrz ε hε, hrw ε hε, hD, hE, h] with a ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ hDa hEa ha
  obtain ⟨j, k, hjk, e, -, hn, hm⟩ := hC a hDa hEa ha
  have h' := (hjk.mono hR'.le).comp_isMapIso (isMapIso_unmarked hn)
  have hball : closedBall (0 : ℂ) r₀ ⊆ closedBall 0 1 :=
    closedBall_subset_closedBall (hr₀.2.trans hr.2)
  obtain ⟨H, hH, hHD⟩ := h₀'.exists_isNearlyWithinBy hR1 hD₀' hE₀' (hDa.mono hR'.le)
    (hEa.mono hR'.le) h' hz hw (hr₀.2.trans hr.2) (fun s x hx => hzR s x (image_mono hball hx))
    (fun s x hx => hwR s x (image_mono hball hx)) hg₁ hg₂
    (c := Sum.elim (fun s => c (.inl s)) Fin.elim0) (fun l b v _ => hcz l b v)
    fun l b v _ => hcw l b v
  have h1 := NodalCurve.IsNearlyWithinBy.of_unmarked (C := toNodalCurve (C a)) hr₀.1
    (fun s => hball.trans (hc.1 s).2.2.2)
    (fun s s' hs => (hc.2 hs).mono (image_mono hball) (image_mono hball)) hH fun i => by
      refine ⟨C₀.mark i, ⟨0, mem_ball_self hr₀.1, ?_⟩, ?_⟩
      · rw [← (hc.1 (.inr i)).2.2.1]
        exact (c (.inr i)).left_inv (hc.1 (.inr i)).2.1
      · obtain ⟨x, y, rfl⟩ := hnum i
        refine (congrArg H (hmark₀ x y)).trans ((hHD _ _ (hσ x y)).trans ?_)
        exact (congrArg e.toEquiv.symm (hm x y)).symm.trans (e.toEquiv.symm_apply_apply _)
  exact ⟨_, (hren r₀ ε (C a) H (isNearlyWithinBy_toNodalCurve.1 h1)).of_le hc₁ hr₀.1 hr₀.2 hr.2⟩

end GromovWitten
