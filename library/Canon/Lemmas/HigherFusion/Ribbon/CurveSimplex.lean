import Canon.Lemmas.Bordism.Higher.Parametrization
import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.LocalEquation
import Canon.Lemmas.Bordism.Higher.TangentField
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Moving curves in boxes form a simplex of embedded bordisms

Finitely many smooth families of immersed curves in `ℝ³` over an extended simplex, which meet the
boxes of a family of intervals properly and only in translates of each other, avoid the intervals
of the first two directions and cross the levels of the intervals of the third, are the curves of
a simplex of embedded bordisms.

## Main definitions

* `HigherFusion.Ribbon.IsCurveSystem I γ`: the conditions on the families.
* `HigherFusion.Ribbon.curveSet I γ`: the points of the curves in the boxes.
* `HigherFusion.Ribbon.IsCurveSystem.toPBordSimplex`: the simplex.

## Main results

* `HigherFusion.Ribbon.IsCurveSystem.continuousOn_of_comp`: functions on it are continuous as
  soon as they are along the parametrisations.
-/

open Set Filter Topology Function Module
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open HigherBord

variable {l N : ℕ} {k : Fin 3 → ℕ}

/-- The point with parameter `t` of a moving curve over `s`. -/
def curvePoint (γ : ℝ × (Fin (l + 1) → ℝ) → Fin 3 → ℝ) (p : ℝ × ExtSimplex l) : Total 0 3 l :=
  (0, γ (p.1, p.2.1), p.2)

/-- The velocity of a moving curve. -/
def curveVelocity (γ : ℝ × (Fin (l + 1) → ℝ) → Fin 3 → ℝ) (p : ℝ × ExtSimplex l) : Fin 3 → ℝ :=
  fderiv ℝ γ (p.1, p.2.1) (1, 0)

/-- The points of the moving curves in the boxes. -/
def curveSet (I : ∀ i, IntSimplex (k i) l) (γ : Fin N → ℝ × (Fin (l + 1) → ℝ) → Fin 3 → ℝ) :
    Set (Total 0 3 l) :=
  {x | x.2 ∈ boxFamily I ∧ ∃ j t, x.2.1 = γ j (t, x.2.2.1)}

/-- Moving curves that form embedded bordisms in the boxes of `I`. -/
structure IsCurveSystem (I : ∀ i, IntSimplex (k i) l)
    (γ : Fin N → ℝ × (Fin (l + 1) → ℝ) → Fin 3 → ℝ) : Prop where
  smooth : ∀ j, ContDiff ℝ ∞ (γ j)
  velocity_ne : ∀ j p, (curvePoint (γ j) p).2 ∈ boxFamily I → curveVelocity (γ j) p ≠ 0
  unique : ∀ j j' t t' (s : ExtSimplex l), (γ j (t, s.1), s) ∈ boxFamily I →
    γ j (t, s.1) = γ j' (t', s.1) →
      j = j' ∧ ∀ u (x : ExtSimplex l), γ j (u + (t' - t), x.1) = γ j (u, x.1)
  proper : ∀ j, ∀ K ⊆ boxFamily I, IsCompact K → ∃ R : ℝ, ∀ t (s : ExtSimplex l),
    (γ j (t, s.1), s) ∈ K → ∃ t', |t'| ≤ R ∧ γ j (t', s.1) = γ j (t, s.1)
  avoid : ∀ i : Fin 3, i ≠ 2 → ∀ (m : Fin (k i + 1)) j p,
    (curvePoint (γ j) p).2 ∈ boxFamily I →
      ¬ ((I i).a m p.2 ≤ (curvePoint (γ j) p).2.1 i ∧
        (curvePoint (γ j) p).2.1 i ≤ (I i).b m p.2)
  cut : ∀ (m : Fin (k 2 + 1)) j p, (curvePoint (γ j) p).2 ∈ boxFamily I →
    (I 2).a m p.2 ≤ (curvePoint (γ j) p).2.1 2 → (curvePoint (γ j) p).2.1 2 ≤ (I 2).b m p.2 →
      curveVelocity (γ j) p 2 ≠ 0

/-- The affine parametrisation of the extended simplex by the coordinates with index at least
one, read as a map into `ℝ^(l+1)`. -/
def simplexLift (a : Fin (l + 1) → ℝ) : Fin (l + 1) → ℝ :=
  Fin.snoc (fun i => a i.succ) (1 - ∑ i : Fin l, a i.succ)

/-- The linear part of the parametrisation of the extended simplex. -/
def simplexLiftDir (a : Fin (l + 1) → ℝ) : Fin (l + 1) → ℝ :=
  Fin.snoc (fun i => a i.succ) (-∑ i : Fin l, a i.succ)

/-- The parametrisation takes values in the extended simplex. -/
theorem sum_simplexLift (a : Fin (l + 1) → ℝ) : ∑ i, simplexLift a i = 1 := by
  simp [Fin.sum_univ_castSucc, simplexLift]

/-- The parametrisation is smooth. -/
theorem contDiff_simplexLift : ContDiff ℝ ∞ (simplexLift (l := l)) := by
  refine contDiff_pi.2 fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    simp only [simplexLift, Fin.snoc_last]
    exact contDiff_const.sub (ContDiff.sum fun j _ => contDiff_apply ℝ ℝ _)
  | cast i =>
    simp only [simplexLift, Fin.snoc_castSucc]
    exact contDiff_apply ℝ ℝ _

/-- The derivative of the parametrisation. -/
theorem hasFDerivAt_simplexLift (a e : Fin (l + 1) → ℝ) :
    fderiv ℝ simplexLift a e = simplexLiftDir e := by
  have h := ((contDiff_simplexLift (l := l)).differentiable (by simp) a).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add a)
      (by simp)
  rw [one_smul] at h
  refine h.unique (hasDerivAt_pi.2 fun i => ?_)
  induction i using Fin.lastCases with
  | last =>
    simp only [simplexLiftDir, Fin.snoc_last, comp_apply, simplexLift, Pi.add_apply,
      Pi.smul_apply, id_eq, smul_eq_mul]
    exact (HasDerivAt.fun_sum fun j _ => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e j.succ)).const_add (a j.succ)).const_sub 1
  | cast i =>
    simp only [simplexLiftDir, Fin.snoc_castSucc, comp_apply, simplexLift, Pi.add_apply,
      Pi.smul_apply, id_eq, smul_eq_mul]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e i.succ)).const_add (a i.succ)

/-- The coordinates of a time and a point of the extended simplex. -/
def curveCoord (p : ℝ × ExtSimplex l) : Fin (l + 1) → ℝ :=
  Fin.cons p.1 fun i => p.2.1 i.castSucc

/-- The parametrisation undoes the coordinates. -/
theorem simplexLift_curveCoord (p : ℝ × ExtSimplex l) : simplexLift (curveCoord p) = p.2.1 := by
  refine funext fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    have h := p.2.2
    rw [Fin.sum_univ_castSucc] at h
    simp only [simplexLift, curveCoord, Fin.snoc_last, Fin.cons_succ]
    linarith
  | cast i => simp [simplexLift, curveCoord]

/-- A curve with its parameter, in the coordinates. -/
def curveChart (γ : ℝ × (Fin (l + 1) → ℝ) → Fin 3 → ℝ) (a : Fin (l + 1) → ℝ) : Ambient 0 3 l :=
  (0, γ (a 0, simplexLift a), simplexLift a)

/-- A curve in coordinates is smooth. -/
theorem contDiff_curveChart {γ : ℝ × (Fin (l + 1) → ℝ) → Fin 3 → ℝ} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (curveChart γ) :=
  contDiff_const.prodMk ((hγ.comp ((contDiff_apply ℝ ℝ 0).prodMk contDiff_simplexLift)).prodMk
    contDiff_simplexLift)

/-- A curve in coordinates is the curve. -/
theorem curveChart_curveCoord (γ : ℝ × (Fin (l + 1) → ℝ) → Fin 3 → ℝ) (p : ℝ × ExtSimplex l) :
    curveChart γ (curveCoord p) = (curvePoint γ p).toAmbient := by
  simp only [curveChart, simplexLift_curveCoord]
  rfl

/-- The derivative of a curve in coordinates. -/
theorem fderiv_curveChart {γ : ℝ × (Fin (l + 1) → ℝ) → Fin 3 → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (a e : Fin (l + 1) → ℝ) : fderiv ℝ (curveChart γ) a e =
      (0, fderiv ℝ γ (a 0, simplexLift a) (e 0, simplexLiftDir e), simplexLiftDir e) := by
  have hS := ((contDiff_simplexLift (l := l)).differentiable (by simp) a).hasFDerivAt
  have h := (hasFDerivAt_const (0 : Fin 0 → ℝ) a).prodMk
    (((hγ.differentiable (by simp) _).hasFDerivAt.comp a
      ((hasFDerivAt_apply (0 : Fin (l + 1)) a).prodMk hS)).prodMk hS)
  rw [show fderiv ℝ (curveChart γ) a = _ from h.fderiv]
  simp [hasFDerivAt_simplexLift]

/-- The coordinates of the boxes and the simplex as a closed subspace of the ambient space. -/
theorem isClosedEmbedding_boxAmbient (l : ℕ) : IsClosedEmbedding
    fun q : (Fin 3 → ℝ) × ExtSimplex l => ((0, q.1, q.2.1) : Ambient 0 3 l) := by
  have hi : IsClosedEmbedding (Subtype.val : ExtSimplex l → Fin (l + 1) → ℝ) :=
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
      continuous_const).isClosedEmbedding_subtypeVal
  have h0 : IsClosedEmbedding (Prod.mk (0 : Fin 0 → ℝ) :
      (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Ambient 0 3 l) :=
    ⟨isEmbedding_prodMkRight 0, by
      rw [Set.range_eq_univ.2 fun z => ⟨z.2, Prod.ext (Subsingleton.elim _ _) rfl⟩]
      exact isClosed_univ⟩
  exact h0.comp (IsClosedEmbedding.id.prodMap hi)

namespace IsCurveSystem

variable {I : ∀ i, IntSimplex (k i) l} {γ : Fin N → ℝ × (Fin (l + 1) → ℝ) → Fin 3 → ℝ}
  (hγ : IsCurveSystem I γ)
include hγ

/-- The part over a compact part of the boxes is compact. -/
theorem isCompact_inter {K : Set ((Fin 3 → ℝ) × ExtSimplex l)} (hK : K ⊆ boxFamily I)
    (hKc : IsCompact K) : IsCompact (curveSet I γ ∩ Prod.snd ⁻¹' K) := by
  choose R hR using fun j => hγ.proper j K hK hKc
  have hc : ∀ j, Continuous (curvePoint (γ j)) := fun j => continuous_const.prodMk
    (((hγ.smooth j).continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).prodMk continuous_snd)
  have h : curveSet I γ ∩ Prod.snd ⁻¹' K = ⋃ j, curvePoint (γ j) ''
      (Icc (-R j) (R j) ×ˢ (Prod.snd '' K) ∩ (fun p => (curvePoint (γ j) p).2) ⁻¹' K) := by
    ext x
    constructor
    · rintro ⟨⟨hx, j, t, ht⟩, hxK⟩
      have htK : (γ j (t, x.2.2.1), x.2.2) ∈ K := by
        rw [← ht]
        exact hxK
      obtain ⟨t', ht', ht'e⟩ := hR j t x.2.2 htK
      refine mem_iUnion.2 ⟨j, (t', x.2.2), ⟨⟨abs_le.1 ht', x.2, hxK, rfl⟩, ?_⟩, ?_⟩
      · show (γ j (t', x.2.2.1), x.2.2) ∈ K
        rwa [ht'e]
      · exact Prod.ext (Subsingleton.elim _ _) (Prod.ext (ht'e.trans ht.symm) rfl)
    · intro hx
      obtain ⟨j, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hx
      exact ⟨⟨hK hp, j, p.1, rfl⟩, hp⟩
  rw [h]
  refine isCompact_iUnion fun j => IsCompact.image ?_ (hc j)
  exact (isCompact_Icc.prod (hKc.image continuous_snd)).inter_right
    (hKc.isClosed.preimage (continuous_snd.comp (hc j)))

/-- Near a point of the system the system is one curve in coordinates: the coordinates have a
continuous inverse there. -/
theorem exists_chart (j : Fin N) (p : ℝ × ExtSimplex l)
    (hp : (curvePoint (γ j) p).2 ∈ boxFamily I) :
    ∃ (U : Set (Fin (l + 1) → ℝ)) (W : Set (Ambient 0 3 l)) (g : Ambient 0 3 l → Fin (l + 1) → ℝ),
      IsOpen U ∧ curveCoord p ∈ U ∧ IsOpen W ∧ (curvePoint (γ j) p).toAmbient ∈ W ∧
        Injective (fderiv ℝ (curveChart (γ j)) (curveCoord p)) ∧
        curveChart (γ j) '' U = Total.toAmbient '' curveSet I γ ∩ W ∧
        Continuous g ∧ ∀ a ∈ U, g (curveChart (γ j) a) = a := by
  set h := curveChart (γ j)
  have hh : ContDiff ℝ ∞ h := contDiff_curveChart (hγ.smooth j)
  have hinj : Injective (fderiv ℝ h (curveCoord p)) := by
    refine (injective_iff_map_eq_zero _).2 fun e he => ?_
    rw [fderiv_curveChart (hγ.smooth j)] at he
    have h2 : simplexLiftDir e = 0 := congrArg (fun z : Ambient 0 3 l => z.2.2) he
    have h1 : fderiv ℝ (γ j) (curveCoord p 0, simplexLift (curveCoord p))
        (e 0, simplexLiftDir e) = 0 := congrArg (fun z : Ambient 0 3 l => z.2.1) he
    rw [h2, simplexLift_curveCoord] at h1
    have hes : ∀ i : Fin l, e i.succ = 0 := fun i => by
      simpa [simplexLiftDir] using congrFun h2 i.castSucc
    by_contra hne
    have h0 : e 0 ≠ 0 := fun h0 => hne (funext fun i => Fin.cases h0 hes i)
    refine hγ.velocity_ne j p hp ?_
    rw [show ((e 0, 0) : ℝ × (Fin (l + 1) → ℝ)) = e 0 • (1, 0) by simp, map_smul,
      smul_eq_zero] at h1
    simpa [curveVelocity, curveCoord] using h1.resolve_left h0
  -- the inverse of the coordinates
  obtain ⟨ρl, hρl⟩ := (fderiv ℝ h (curveCoord p)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  let ρ : Ambient 0 3 l →L[ℝ] Fin (l + 1) → ℝ := LinearMap.toContinuousLinearMap ρl
  obtain ⟨τ, hτ, hτq, -⟩ := exists_smooth_localInverse (q := fun a => ρ (h a))
    (ρ.contDiff.comp hh) (x := curveCoord p) fun v => by
      rw [show (fun a => ρ (h a)) = ρ ∘ h from rfl,
        fderiv_comp _ ρ.differentiableAt (hh.differentiable (by simp) _), ρ.fderiv]
      exact LinearMap.congr_fun hρl v
  obtain ⟨U₁, hU₁, hU₁o, hpU₁⟩ := eventually_nhds_iff.1 hτq
  obtain ⟨O, hO, hOI⟩ := exists_isOpen_ambient_box 0 I
  -- a compact neighbourhood of the point in the boxes
  obtain ⟨V, hV, hpV, hVcl, hVO⟩ : ∃ V : Set (Ambient 0 3 l), IsOpen V ∧
      (curvePoint (γ j) p).toAmbient ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ O := by
    obtain ⟨K, hK, hK1, hK2⟩ :=
      exists_compact_subset hO ((hOI (curvePoint (γ j) p)).2 hp)
    exact ⟨interior K, isOpen_interior, hK1,
      hK.closure_of_subset interior_subset |>.of_isClosed_subset isClosed_closure subset_rfl,
      (closure_minimal interior_subset hK.isClosed).trans hK2⟩
  set K : Set ((Fin 3 → ℝ) × ExtSimplex l) :=
    (fun q : (Fin 3 → ℝ) × ExtSimplex l => ((0, q.1, q.2.1) : Ambient 0 3 l)) ⁻¹' closure V
  have hKI : K ⊆ boxFamily I := fun q hq => (hOI (0, q)).1 (hVO hq)
  have hKc : IsCompact K := (isClosedEmbedding_boxAmbient l).isCompact_preimage hVcl
  choose R hR using fun j' => hγ.proper j' K hKI hKc
  have hcP : ∀ j', Continuous fun q : ℝ × ExtSimplex l => (curvePoint (γ j') q).toAmbient :=
    fun j' => continuous_const.prodMk (((hγ.smooth j').continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).prodMk
        (continuous_subtype_val.comp continuous_snd))
  let G : Fin N → Set (ℝ × ExtSimplex l) := fun j' =>
    interior {q | ∃ a ∈ U₁, h a = (curvePoint (γ j') q).toAmbient}
  let C : Fin N → Set (ℝ × ExtSimplex l) := fun j' =>
    (Icc (-R j') (R j') ×ˢ (Prod.snd '' K) ∩
      (fun q => (curvePoint (γ j') q).2) ⁻¹' K) \ G j'
  have hCc : ∀ j', IsCompact ((fun q => (curvePoint (γ j') q).toAmbient) '' C j') := fun j' =>
    ((((isCompact_Icc.prod (hKc.image continuous_snd)).inter_right
      (hKc.isClosed.preimage (continuous_snd.comp (continuous_const.prodMk
        (((hγ.smooth j').continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).prodMk continuous_snd))))).diff
        isOpen_interior).image (hcP j'))
  set W : Set (Ambient 0 3 l) :=
    (V ∩ O) ∩ ⋂ j', ((fun q => (curvePoint (γ j') q).toAmbient) '' C j')ᶜ
  have hW : IsOpen W := (hV.inter hO).inter
    (isOpen_iInter_of_finite fun j' => (hCc j').isClosed.isOpen_compl)
  have hpW : (curvePoint (γ j) p).toAmbient ∈ W := by
    refine ⟨⟨hpV, (hOI _).2 hp⟩, mem_iInter.2 fun j' => ?_⟩
    rintro ⟨q, ⟨-, hqG⟩, hq⟩
    refine hqG ?_
    -- a parameter of the point is a translate of the given one
    have hq' : curvePoint (γ j') q = curvePoint (γ j) p := Total.toAmbient_injective hq
    have hs : q.2 = p.2 := congrArg (fun z : Total 0 3 l => z.2.2) hq'
    have hval : γ j (p.1, p.2.1) = γ j' (q.1, p.2.1) := by
      have h := congrArg (fun z : Total 0 3 l => z.2.1) hq'
      simp only [curvePoint, hs] at h
      exact h.symm
    obtain ⟨hjj, hshift⟩ := hγ.unique j j' p.1 q.1 p.2 hp hval
    subst hjj
    let A : ℝ × ExtSimplex l → Fin (l + 1) → ℝ := fun q' =>
      curveCoord (q'.1 - (q.1 - p.1), q'.2)
    have hA : Continuous A := continuous_pi fun i => Fin.cases
      (continuous_fst.sub continuous_const)
      (fun i => ((continuous_apply i.castSucc).comp
        (continuous_subtype_val.comp (continuous_snd (X := ℝ) (Y := ExtSimplex l))))) i
    refine mem_interior.2 ⟨A ⁻¹' U₁, fun q' hq' => ⟨A q', hq', ?_⟩, hU₁o.preimage hA, ?_⟩
    · simp only [h, A, curveChart_curveCoord]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show γ j (q'.1 - (q.1 - p.1), q'.2.1) = γ j (q'.1, q'.2.1)
      rw [← hshift (q'.1 - (q.1 - p.1)) q'.2, sub_add_cancel]
    · have : A q = curveCoord p := by simp [A, hs]
      rw [Set.mem_preimage, this]
      exact hpU₁
  refine ⟨U₁ ∩ h ⁻¹' W, W, fun e => τ (ρ e), hU₁o.inter (hW.preimage hh.continuous),
    ⟨hpU₁, by rw [Set.mem_preimage, show h _ = _ from curveChart_curveCoord _ p]; exact hpW⟩,
    hW, hpW, hinj, ?_, hτ.continuous.comp ρ.continuous, fun a ha => hU₁ a ha.1⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨a, ⟨-, ha⟩, rfl⟩
    have hx : h a = Total.toAmbient ((0, γ j (a 0, simplexLift a),
      ⟨simplexLift a, sum_simplexLift a⟩) : Total 0 3 l) := rfl
    refine ⟨⟨_, ⟨?_, j, a 0, rfl⟩, hx.symm⟩, ha⟩
    exact (hOI _).1 (hx ▸ ha.1.2)
  · rintro _ ⟨⟨x, ⟨hx, j', t, ht⟩, rfl⟩, hxW⟩
    have hxK : x.2 ∈ K := by
      show ((0, x.2.1, x.2.2.1) : Ambient 0 3 l) ∈ closure V
      rw [show ((0, x.2.1, x.2.2.1) : Ambient 0 3 l) = x.toAmbient from
        Prod.ext (Subsingleton.elim _ _) rfl]
      exact subset_closure hxW.1.1
    have htK : (γ j' (t, x.2.2.1), x.2.2) ∈ K := by
      rw [← ht]
      exact hxK
    obtain ⟨t', ht', ht'e⟩ := hR j' t x.2.2 htK
    have hxe : (curvePoint (γ j') (t', x.2.2)).toAmbient = x.toAmbient :=
      congrArg Total.toAmbient (Prod.ext (Subsingleton.elim _ _)
        (Prod.ext (ht'e.trans ht.symm) rfl))
    have hG : (t', x.2.2) ∈ G j' := by
      by_contra hG
      refine mem_iInter.1 hxW.2 j' ⟨(t', x.2.2), ⟨⟨⟨abs_le.1 ht', x.2, hxK, rfl⟩, ?_⟩, hG⟩, hxe⟩
      show (γ j' (t', x.2.2.1), x.2.2) ∈ K
      rwa [ht'e]
    obtain ⟨a, ha, hae⟩ := interior_subset (s := {q | ∃ a ∈ U₁, h a = _}) hG
    have hax : h a = x.toAmbient := hae.trans hxe
    exact ⟨a, ⟨ha, by rw [Set.mem_preimage, hax]; exact hxW⟩, hax⟩

/-- The system has near each point a local equation whose kernel is the image of the derivative
of the coordinates. -/
theorem exists_equation (j : Fin N) (p : ℝ × ExtSimplex l)
    (hp : (curvePoint (γ j) p).2 ∈ boxFamily I) :
    ∃ (c : ℕ) (F : Ambient 0 3 l → Fin c → ℝ), c + (1 + l) = finrank ℝ (Ambient 0 3 l) ∧
      IsLocalEquation (Total.toAmbient '' curveSet I γ) (curvePoint (γ j) p).toAmbient F ∧
      ∀ e, fderiv ℝ F (curvePoint (γ j) p).toAmbient e = 0 ↔
        ∃ a, fderiv ℝ (curveChart (γ j)) (curveCoord p) a = e := by
  obtain ⟨U, W, g, hU, hpU, hW, -, hinj, himg, hg, hgh⟩ := hγ.exists_chart j p hp
  obtain ⟨c, F, hc, hF, hker⟩ := exists_isLocalEquation_of_parametrization hU hpU
    (contDiff_curveChart (hγ.smooth j)).contDiffOn hinj hW himg hg.continuousOn hgh
  rw [curveChart_curveCoord] at hF hker
  exact ⟨c, F, by omega, hF, fun e => SetLike.ext_iff.1 hker e⟩

/-- The moving curves as a simplex of embedded bordisms. -/
def toPBordSimplex : PBordSimplex 0 1 3 k l where
  I := I
  M := curveSet I γ
  subset_box _ hx := hx.1
  isBounded := (Set.subsingleton_of_subsingleton (s := Prod.fst '' curveSet I γ)).finite.isBounded
  isClosed x hx hxI := by
    obtain ⟨O, hO, hOI⟩ := exists_isOpen_ambient_box 0 I
    obtain ⟨K, hK, hxK, hKO⟩ := exists_compact_subset hO ((hOI x).2 hxI)
    set K' : Set ((Fin 3 → ℝ) × ExtSimplex l) :=
      (fun q : (Fin 3 → ℝ) × ExtSimplex l => ((0, q.1, q.2.1) : Ambient 0 3 l)) ⁻¹' K
    have hK' : IsCompact K' := (isClosedEmbedding_boxAmbient l).isCompact_preimage hK
    have hK'I : K' ⊆ boxFamily I := fun q hq => (hOI (0, q)).1 (hKO hq)
    refine ((hγ.isCompact_inter hK'I hK').isClosed.closure_subset ?_).1
    have hV : IsOpen (Total.toAmbient ⁻¹' interior K : Set (Total 0 3 l)) :=
      isOpen_interior.preimage Total.continuous_toAmbient
    refine closure_mono ?_ (hV.inter_closure ⟨hxK, hx⟩)
    rintro z ⟨hzV, hz⟩
    refine ⟨hz, ?_⟩
    show ((0, z.2.1, z.2.2.1) : Ambient 0 3 l) ∈ K
    rw [show ((0, z.2.1, z.2.2.1) : Ambient 0 3 l) = z.toAmbient from
      Prod.ext (Subsingleton.elim _ _) rfl]
    exact interior_subset (X := Ambient 0 3 l) hzV
  proper K hK hKc := hγ.isCompact_inter hK hKc
  submersion := by
    rintro ⟨x₀, x₁, s⟩ ⟨hx, j, t, ht⟩
    obtain rfl : x₁ = γ j (t, s.1) := ht
    obtain rfl : x₀ = 0 := Subsingleton.elim _ _
    obtain ⟨c, F, hc, hF, hker⟩ := hγ.exists_equation j (t, s) hx
    refine ⟨mem_image_of_mem _ ⟨hx, j, t, rfl⟩, c, F, hc, hF, fun e he => ?_, fun w hw => ?_⟩
    · obtain ⟨a, rfl⟩ := (hker e).1 he
      rw [fderiv_curveChart (hγ.smooth j), mem_simplexDirection]
      show ∑ i, simplexLiftDir a i = 0
      simp [Fin.sum_univ_castSucc, simplexLiftDir]
    · rw [mem_simplexDirection, Fin.sum_univ_castSucc] at hw
      refine ⟨_, (hker _).2 ⟨Fin.cons 0 fun i => w i.castSucc, rfl⟩, ?_⟩
      rw [fderiv_curveChart (hγ.smooth j)]
      refine funext fun i => ?_
      show simplexLiftDir _ i = w i
      induction i using Fin.lastCases with
      | last => simp [simplexLiftDir]; linarith
      | cast i => simp [simplexLiftDir]
  cut_submersive := by
    rintro i m ⟨x₀, x₁, s⟩ ⟨hx, j, t, ht⟩ h1 h2
    obtain rfl : x₁ = γ j (t, s.1) := ht
    obtain rfl : x₀ = 0 := Subsingleton.elim _ _
    obtain rfl : i = 2 := by
      by_contra hi
      exact hγ.avoid i hi m j (t, s) hx ⟨h1, h2⟩
    obtain ⟨c, F, hc, hF, hker⟩ := hγ.exists_equation j (t, s) hx
    refine ⟨mem_image_of_mem _ ⟨hx, j, t, rfl⟩, c, F, hc, hF, fun e he => ?_, fun w hw => ?_⟩
    · obtain ⟨a, rfl⟩ := (hker e).1 he
      rw [fderiv_curveChart (hγ.smooth j)]
      refine ⟨trivial, ?_⟩
      rw [SetLike.mem_coe, mem_simplexDirection]
      show ∑ i, simplexLiftDir a i = 0
      simp [Fin.sum_univ_castSucc, simplexLiftDir]
    · obtain ⟨-, hw⟩ := hw
      rw [SetLike.mem_coe, mem_simplexDirection, Fin.sum_univ_castSucc] at hw
      set d := fderiv ℝ (γ j) (t, s.1) (0, w.2) with hd
      refine ⟨_, (hker _).2 ⟨Fin.cons ((w.1 ⟨2, le_rfl⟩ - d 2) /
        curveVelocity (γ j) (t, s) 2) fun i => w.2 i.castSucc, rfl⟩, ?_⟩
      rw [fderiv_curveChart (hγ.smooth j)]
      have hdir : ∀ c : ℝ, simplexLiftDir (Fin.cons c fun i : Fin l => w.2 i.castSucc) = w.2 :=
        fun c => funext fun i => by
          induction i using Fin.lastCases with
          | last => simp [simplexLiftDir]; linarith
          | cast i => simp [simplexLiftDir]
      refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (hdir _)
      obtain rfl : i = 2 := le_antisymm (Fin.le_last i) hi
      show fderiv ℝ (γ j) _ (_, simplexLiftDir _) 2 = _
      rw [hdir, simplexLift_curveCoord]
      simp only [curveCoord, Fin.cons_zero]
      have hsplit : ∀ c : ℝ, fderiv ℝ (γ j) (t, s.1) (c, w.2) 2 =
          c * curveVelocity (γ j) (t, s) 2 + d 2 := fun c => by
        rw [show ((c, w.2) : ℝ × (Fin (l + 1) → ℝ)) = c • (1, 0) + (0, w.2) by simp, map_add,
          map_smul]
        rfl
      rw [hsplit, div_mul_cancel₀ _ (hγ.cut m j (t, s) hx h1 h2), sub_add_cancel]

/-- A function on the curves is continuous when it is along each parametrisation. -/
theorem continuousOn_of_comp {Y : Type*} [TopologicalSpace Y] {f : Total 0 3 l → Y}
    (hf : ∀ j, ContinuousOn (fun p => f (curvePoint (γ j) p))
      {p | (curvePoint (γ j) p).2 ∈ boxFamily I}) : ContinuousOn f (curveSet I γ) := by
  rintro ⟨x₀, x₁, s⟩ ⟨hx, j, t, ht⟩
  obtain rfl : x₁ = γ j (t, s.1) := ht
  obtain rfl : x₀ = 0 := Subsingleton.elim _ _
  obtain ⟨U, W, g, -, hpU, hW, hpW, -, himg, hg, hgh⟩ := hγ.exists_chart j (t, s) hx
  set P : Total 0 3 l → ℝ × ExtSimplex l := fun z => (g z.toAmbient 0, z.2.2)
  have hP : Continuous P := ((continuous_apply 0).comp (hg.comp Total.continuous_toAmbient)).prodMk
    (continuous_snd.comp continuous_snd)
  have hPe : ∀ z ∈ curveSet I γ ∩ Total.toAmbient ⁻¹' W, curvePoint (γ j) (P z) = z := by
    rintro z ⟨hz, hzW⟩
    obtain ⟨a, ha, hae⟩ := himg.symm.subset ⟨mem_image_of_mem _ hz, hzW⟩
    have hga : g z.toAmbient = a := by rw [← hae]; exact hgh a ha
    have hs : simplexLift a = z.2.2.1 := congrArg (fun e : Ambient 0 3 l => e.2.2) hae
    have hγa : γ j (a 0, simplexLift a) = z.2.1 := congrArg (fun e : Ambient 0 3 l => e.2.1) hae
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ rfl)
    show γ j (g z.toAmbient 0, z.2.2.1) = z.2.1
    rw [hga, ← hs, hγa]
  refine (continuousWithinAt_inter ((hW.preimage Total.continuous_toAmbient).mem_nhds hpW)).1 ?_
  refine ((hf j).comp hP.continuousOn fun z hz => ?_).congr (fun z hz => ?_) _ ?_
  · rw [Set.mem_ofPred_eq, hPe z hz]
    exact hz.1.1
  · show f z = f (curvePoint (γ j) (P z))
    rw [hPe z hz]
  · exact ⟨⟨hx, j, t, rfl⟩, hpW⟩

end IsCurveSystem

end HigherFusion.Ribbon
