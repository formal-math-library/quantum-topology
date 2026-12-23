/-
The class and the odd count of a product of triangles with pinned discs.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.ProductTriangleCount
import Canon.Lemmas.FloerAnalysis.SURG.TriangleParity
import Canon.Lemmas.FloerAnalysis.Stab.DiscAvoidance
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.DiagTriangle

/-!
# Products of triangle factors

A factor is a conformal triangle in a surface, immersed or embedded, that is the only triangle in
its image with its sides and vertices and whose image holds no disc from a vertex with the sides
there but the constant one.  Where the sides turn as straight ones in an immersed chart, the
product of factors with disjoint images is a triangle of index zero, the only one of the complex
structure in the classes that vanish where its own class does, and so along families that tend
to the complex structure the triangles in these classes are eventually odd in number.

## Main definitions

* `FloerAnalysis.HasNoDisc`: only the constant disc from a point with two sides.
* `FloerAnalysis.IsTriangleFactor`: the factors.
* `FloerAnalysis.HasFactorTurns`: the directions along a factor.

## Main results

* `FloerAnalysis.exists_factorClass`: the class of the product.
* `FloerAnalysis.hasMultiplicity_factors`: its multiplicity at a point.
* `FloerAnalysis.hasOddCountAt_factors`: the odd count.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.ClassMaslov Manifold3
  SymmetricProductSpace

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

section Factor

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- *No disc in `K` from `p`* with the right half of the circle on `A` and the left one on `B`:
a holomorphic one with `p` at `-i` or at `i` is constant. -/
def HasNoDisc (A B K : Set S) (p : S) : Prop :=
  ∀ (f : ℂ → S) (z₀ : ℂ), z₀ = -Complex.I ∨ z₀ = Complex.I →
    ContinuousOn f (closedBall 0 1) → MapsTo f (closedBall 0 1) K →
    (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) → f z₀ = p →
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ A) → (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → f z ∈ B) →
    ∀ z ∈ closedBall (0 : ℂ) 1, f z = p

/-- *A triangle factor*: the map `Ψ` is the only holomorphic triangle in its image with the sides
on `A`, `B`, `C` and its vertices, and the image has no disc at a vertex with the two sides
there. -/
structure IsTriangleFactor (A B C : Set S) (Ψ : ℂ → S) : Prop where
  /-- The map is continuous. -/
  continuousOn : ContinuousOn Ψ (closedBall 0 1)
  /-- It is holomorphic inside. -/
  mdifferentiableAt : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Ψ z
  /-- It is the only triangle in its image. -/
  eqOn : ∀ f : ℂ → S, ContinuousOn f (closedBall 0 1) →
    MapsTo f (closedBall 0 1) (Ψ '' closedBall 0 1) →
    (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) →
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ A) →
    (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → f z ∈ B) →
    (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → f z ∈ C) →
    (∀ z : ℂ, z = -Complex.I ∨ z = -1 ∨ z = Complex.I → f z = Ψ z) →
    EqOn f Ψ (closedBall 0 1)
  /-- No disc at the first vertex. -/
  noDisc_x : HasNoDisc A B (Ψ '' closedBall 0 1) (Ψ (-Complex.I))
  /-- No disc at the second vertex. -/
  noDisc_y : HasNoDisc B C (Ψ '' closedBall 0 1) (Ψ (-1))
  /-- No disc at the third vertex. -/
  noDisc_v : HasNoDisc A C (Ψ '' closedBall 0 1) (Ψ Complex.I)

/-- The sides of `Ψ` lie on `α`, `β`, `γ` and in an immersed chart their directions have
continuous arguments with shifts at the vertices that add up as for straight sides. -/
def HasFactorTurns (α β γ : Circle → S) (Ψ : ℂ → S) : Prop :=
  ∃ (h : ℂ → S) (O : Set ℂ) (χ : ℂ → OpenPartialHomeomorph S ℂ) (w : ℂ → ℂ)
    (σa σb σc : ℝ → Circle) (La Lb Lc : ℝ → ℝ) (mx my : ℤ),
    IsImmersedChart h O χ ∧ ContinuousOn w (closedBall 0 1) ∧ MapsTo w (closedBall 0 1) O ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, h (w z) = Ψ z) ∧
    ContinuousOn La (Icc (-(π / 2)) (π / 2)) ∧ ContinuousOn Lc (Icc (π / 2) π) ∧
    ContinuousOn Lb (Icc π (3 * π / 2)) ∧
    (∀ t ∈ Icc (-(π / 2)) (π / 2),
      α (σa t) = Ψ (Complex.exp (t * Complex.I)) ∧
      turn (chartVelocity (χ (w (Complex.exp (t * Complex.I)))) α (σa t)) =
        Complex.exp ((2 * La t : ℝ) * Complex.I)) ∧
    (∀ t ∈ Icc (π / 2) π,
      γ (σc t) = Ψ (Complex.exp (t * Complex.I)) ∧
      turn (chartVelocity (χ (w (Complex.exp (t * Complex.I)))) γ (σc t)) =
        Complex.exp ((2 * Lc t : ℝ) * Complex.I)) ∧
    (∀ t ∈ Icc π (3 * π / 2),
      β (σb t) = Ψ (Complex.exp (t * Complex.I)) ∧
      turn (chartVelocity (χ (w (Complex.exp (t * Complex.I)))) β (σb t)) =
        Complex.exp ((2 * Lb t : ℝ) * Complex.I)) ∧
    Lb (3 * π / 2) - La (-(π / 2)) + mx * π ∈ Ioo 0 π ∧
    Lc π - Lb π + my * π ∈ Ioo 0 π ∧
    Lc (π / 2) - La (π / 2) + ((mx + my : ℤ) : ℝ) * π ∈ Ioo 0 π

/-- The sides are on the curves. -/
theorem HasFactorTurns.mem {α β γ : Circle → S} {Ψ : ℂ → S} (h : HasFactorTurns α β γ Ψ)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re → Ψ z ∈ range α) ∧ (z.re ≤ 0 → z.im ≤ 0 → Ψ z ∈ range β) ∧
      (z.re ≤ 0 → 0 ≤ z.im → Ψ z ∈ range γ) := by
  obtain ⟨_, _, _, _, σa, σb, σc, _, _, _, _, _, _, _, _, _, _, _, _, ha, hc, hb, -, -, -⟩ := h
  have hπ := Real.pi_pos
  have hend : z.re ≤ 0 → z.im = 0 → z = Complex.exp ((π : ℝ) * Complex.I) := fun hre h0 => by
    have hn := Complex.sq_norm z
    rw [hz, Complex.normSq_apply, h0] at hn
    rw [Complex.exp_pi_mul_I]
    exact Complex.ext (by simp; nlinarith) (by simp [h0])
  refine ⟨fun hre => ?_, fun hre him => ?_, fun hre him => ?_⟩
  · refine ⟨σa z.arg, (ha _ (abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hre))).1.trans ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at this
    rw [this]
  all_goals
    obtain ⟨t, ht, het⟩ := HS.mem_arc_of_re_nonpos hz hre
    have het' : Complex.exp (t * Complex.I) = z := het
    have hs : z.im = Real.sin t := by rw [← het', Complex.exp_ofReal_mul_I_im]
  · rcases le_or_gt π t with h1 | h1
    · exact ⟨σb t, (hb t ⟨h1, ht.2⟩).1.trans (congrArg Ψ het')⟩
    · have h0 : z.im = 0 := le_antisymm him
        (hs ▸ Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) h1.le)
      exact ⟨σb π, (hb π ⟨le_rfl, by linarith⟩).1.trans (congrArg Ψ (hend hre h0).symm)⟩
  · rcases le_or_gt t π with h1 | h1
    · exact ⟨σc t, (hc t ⟨ht.1, h1⟩).1.trans (congrArg Ψ het')⟩
    · have h0 : z.im = 0 := by
        refine le_antisymm ?_ him
        rw [hs, show t = t - 2 * π + 2 * π by ring, Real.sin_add_two_pi]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith)
      exact ⟨σc π, (hc π ⟨by linarith, le_rfl⟩).1.trans (congrArg Ψ (hend hre h0).symm)⟩

end Factor

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N} {Ψ : Fin M.d → ℂ → M.Surface}
  (hF : ∀ k, IsTriangleFactor (circleSet (M.curve i)) (circleSet (M.curve j))
    (circleSet (M.curve l)) (Ψ k))
  (hT : ∀ k, HasFactorTurns (M.curve i k) (M.curve j k) (M.curve l k) (Ψ k))
  (hdisj : Pairwise (onFun Disjoint fun k => Ψ k '' closedBall 0 1))
  {x : M.Generator i j} {y : M.Generator j l} {v : M.Generator i l}
  (hx : x.1 = SymmetricProductSpace.mk fun k => Ψ k (-Complex.I))
  (hy : y.1 = SymmetricProductSpace.mk fun k => Ψ k (-1))
  (hv : v.1 = SymmetricProductSpace.mk fun k => Ψ k Complex.I)

include hF in
/-- The image of a factor is compact. -/
theorem isCompact_factor_image (k : Fin M.d) : IsCompact (Ψ k '' closedBall 0 1) :=
  (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hF k).continuousOn

include hF hT hdisj hx hy hv in
/-- **The class of the product**: a triangle of the complex structure of index zero, whose
multiplicities are those of the product. -/
theorem exists_factorClass :
    ∃ (ψ : M.TriClass x y v) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface M.d)),
      (∀ z, u z = SymmetricProductSpace.mk fun k => Ψ k z) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin M.d → ℂ) (fun _ => StandardDisk.smulI 0) ψ ∧
      IsTriangleIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) ψ 0 ∧
      ∀ p, (∀ k, p ∉ Ψ k '' closedBall 0 1) → IsTriangleMultiplicity p ψ 0 := by
  obtain ⟨u, hu, hhol⟩ := exists_productDisc (fun k => (hF k).continuousOn)
    fun k => (hF k).mdifferentiableAt
  have hW : IsWhitneyTriangle (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
      (torus (range ∘ M.curve l)) x.1 y.1 v.1 u := by
    refine ⟨fun z hz => by rw [hu, hz, hx], fun z hz => by rw [hu, hz, hy],
      fun z hz => by rw [hu, hz, hv], fun z h1 h2 => ?_, fun z h1 h2 h3 => ?_,
      fun z h1 h2 h3 => ?_⟩ <;> rw [hu]
    · exact ⟨_, fun k => ((hT k).mem h1).1 h2, rfl⟩
    · exact ⟨_, fun k => ((hT k).mem h1).2.1 h2 h3, rfl⟩
    · exact ⟨_, fun k => ((hT k).mem h1).2.2 h2 h3, rfl⟩
  choose h O χ w σa σb σc La Lb Lc mx my hχ hwc hwO hhw hLac hLcc hLbc ha hc hb hmx hmy hmv
    using hT
  have hcirc : ∀ s : ℝ, Complex.exp (s * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I s).le
  have himg : ∀ m, (h m ∘ w m) '' closedBall 0 1 ⊆ Ψ m '' closedBall 0 1 := fun m =>
    image_subset_iff.2 fun z hz => ⟨z, hz, (hhw m z hz).symm⟩
  have hindex := isTriangleIndex_immersedTriangle (α := M.curve i) (β := M.curve j)
    (γ := M.curve l) hχ hwc hwO (fun m m' hmm => (hdisj hmm).mono (himg m) (himg m'))
    (fun z => (hu z).trans (congrArg _ (funext fun m => (hhw m z z.2).symm))) hW
    (M.isCurveFamily_curve i) (M.isCurveFamily_curve j) (M.isCurveFamily_curve l) 1 1 1
    (σa := fun s m => σa m s) (σb := fun s m => σb m s) (σc := fun s m => σc m s)
    (La := fun s m => La m s) (Lb := fun s m => Lb m s) (Lc := fun s m => Lc m s)
    (fun s hs m => (ha m s hs).1.trans (hhw m _ (hcirc s)).symm)
    (fun s hs m => (hc m s hs).1.trans (hhw m _ (hcirc s)).symm)
    (fun s hs m => (hb m s hs).1.trans (hhw m _ (hcirc s)).symm) hLac hLcc hLbc
    (fun s hs m => (ha m s hs).2) (fun s hs m => (hc m s hs).2) (fun s hs m => (hb m s hs).2)
    hmx hmy hmv fun _ => rfl
  refine ⟨Quot.mk _ ⟨u, hW⟩, u, hu, ⟨hW, rfl, hhol.1, fun z hz => hhol.2 z hz⟩, hindex,
    fun p hp => ⟨u, hW, rfl, ∅, fun _ => 0, fun z hz => iff_of_false ?_ (Finset.notMem_empty z),
      by simp, by simp⟩⟩
  rintro ⟨r, hr, k, rfl⟩
  have hmem : r k ∈ points (u ⟨z, hz⟩) := by
    rw [← show diskExtension u z = u ⟨z, hz⟩ from dif_pos hz, ← hr]
    exact mem_points_mk.2 ⟨k, rfl⟩
  rw [hu] at hmem
  obtain ⟨k', hk'⟩ := mem_points_mk.1 hmem
  exact hp k' ⟨z, hz, hk'⟩

variable {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface M.d)}
  (hu : ∀ z, u z = SymmetricProductSpace.mk fun k => Ψ k z)

include hF hu in
/-- **The multiplicity of the product** at a point off the three families that the factor `k`
takes at the parameters `s`, with derivatives there, and no other factor takes. -/
theorem hasMultiplicity_factors
    (hW : IsWhitneyTriangle (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
      (torus (range ∘ M.curve l)) x.1 y.1 v.1 u)
    {p : M.Surface} (hpi : p ∉ circleSet (M.curve i)) (hpj : p ∉ circleSet (M.curve j))
    (hpl : p ∉ circleSet (M.curve l)) (k : Fin M.d) (s : Finset ℂ)
    (hs : ∀ z, z ∈ s ↔ z ∈ closedBall (0 : ℂ) 1 ∧ Ψ k z = p)
    (hder : ∀ z ∈ s, deriv (fun w => chartAt ℂ p (Ψ k w)) z ≠ 0)
    (hother : ∀ m, m ≠ k → p ∉ Ψ m '' closedBall 0 1) :
    HasMultiplicity SymmetricProductSpace.mk p u s.card := by
  classical
  have hext : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 →
      diskExtension u z = SymmetricProductSpace.mk fun m => Ψ m z := fun {z} hz => by
    simp [diskExtension, hz, hu]
  have hball : ∀ {z : ℂ} {m : Fin M.d}, z ∈ closedBall (0 : ℂ) 1 → Ψ m z = p → ‖z‖ < 1 := by
    intro z m hz he
    refine (mem_closedBall_zero_iff.1 hz).lt_of_ne fun hn => ?_
    have hpt : p ∈ points (u ⟨z, hz⟩) := by
      rw [hu]
      exact mem_points_mk.2 ⟨m, he⟩
    rcases le_total 0 z.re with hre | hre
    · exact hpi (Surgery.mem_circleSet_of_mem_torus (hW.2.2.2.1 ⟨z, hz⟩ hn hre) hpt)
    rcases le_total z.im 0 with him | him
    · exact hpj (Surgery.mem_circleSet_of_mem_torus (hW.2.2.2.2.1 ⟨z, hz⟩ hn hre him) hpt)
    · exact hpl (Surgery.mem_circleSet_of_mem_torus (hW.2.2.2.2.2 ⟨z, hz⟩ hn hre him) hpt)
  have honly : ∀ {z : ℂ} {m : Fin M.d}, z ∈ closedBall (0 : ℂ) 1 → Ψ m z = p → m = k := by
    intro z m hz he
    by_contra hne
    exact hother m hne ⟨z, hz, he⟩
  refine ⟨s, fun _ => 1, fun z hz => ?_, fun z hz => ?_, by simp⟩
  · rw [hs]
    constructor
    · rintro ⟨r, hr, m, hm⟩
      rw [hext hz] at hr
      obtain ⟨π', hπ⟩ := (mk_eq_mk_iff r _).1 hr
      have he : Ψ (π'.symm m) z = p := by
        simpa using (congrFun hπ (π'.symm m)).trans (by simp [hm])
      exact ⟨hz, honly hz he ▸ he⟩
    · exact fun h => ⟨_, (hext hz).symm, k, h.2⟩
  · obtain ⟨hzb, hzp⟩ := (hs z).1 hz
    have hlt := hball hzb hzp
    refine ⟨hlt, fun r hr => ?_, Ψ k,
      (ContinuousLinearMap.toSpanSingleton ℂ
        (deriv (fun w => chartAt ℂ p (Ψ k w)) z)).restrictScalars ℝ,
      hzp, ((hF k).mdifferentiableAt _ (mem_ball_zero_iff.2 hlt)).continuousAt, ?_, ?_,
      Or.inl rfl, ?_⟩
    · rw [hext hzb] at hr
      obtain ⟨π', hπ⟩ := (mk_eq_mk_iff r _).1 hr
      refine ⟨π' k, ?_, fun m hm => ?_⟩
      · simpa using (congrFun hπ k).symm.trans hzp
      · have hm' : Ψ (π'.symm m) z = p := by simpa [hm] using congrFun hπ (π'.symm m)
        rw [← honly hzb hm', π'.apply_symm_apply]
    · filter_upwards [closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hlt)] with w hw
      exact ⟨_, (hext hw).symm, k, rfl⟩
    · have hd : DifferentiableAt ℂ (fun w => chartAt ℂ p (Ψ k w)) z :=
        mdifferentiableAt_iff_differentiableAt.1
          ((mdifferentiableAt_atlas (chart_mem_atlas ℂ p)
            (hzp.symm ▸ mem_chart_source ℂ p)).comp z
            ((hF k).mdifferentiableAt _ (mem_ball_zero_iff.2 hlt)))
      exact hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    · rw [Int.cast_one, one_mul, ModelDisk.det_restrictScalars_toSpanSingleton]
      exact Complex.normSq_pos.2 (hder z hz)

section Test

variable {D₀ : Set M.Surface}
  (hoff : ∀ p ∈ D₀, ∀ m, p ∉ circleSet (M.curve m))
  (hdense : (⋃ k, Ψ k '' closedBall 0 1)ᶜ ⊆ closure D₀)

include hF hdisj hoff hdense

/-- Discs at a vertex with no disc in any factor are seen at the test points. -/
theorem hasPositiveDiscsAt_factors {p₁ p₂ : Fin N} {g : M.Generator p₁ p₂}
    {e : Fin M.d → M.Surface} (he : ∀ k, e k ∈ Ψ k '' closedBall 0 1)
    (hg : g.1 = SymmetricProductSpace.mk e)
    (hno : ∀ k, HasNoDisc (circleSet (M.curve p₁)) (circleSet (M.curve p₂))
      (Ψ k '' closedBall 0 1) (e k)) :
    M.HasPositiveDiscsAt D₀ g := by
  intro q q' φ hq u hu hne
  by_contra hnone
  push Not at hnone
  have hoff' : ∀ p ∈ D₀, ∀ c,
      p ∉ (range ∘ M.curve p₁) c ∧ p ∉ (range ∘ M.curve p₂) c := fun p hp c =>
    ⟨fun h => hoff p hp p₁ (mem_iUnion.2 ⟨c, h⟩), fun h => hoff p hp p₂ (mem_iUnion.2 ⟨c, h⟩)⟩
  have hmult : ∀ p ∈ D₀,
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ M.curve p₁)
        (range ∘ M.curve p₂) p φ 0 := fun p hp => by
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (fun c => (hoff' p hp c).1)
      (fun c => (hoff' p hp c).2) φ
    have hle : n ≤ 0 := not_lt.1 fun h => hnone p hp n h hn
    have hnn : 0 ≤ n := MultiAnalyticData.disc_multiplicity_nonneg_complexStructure hu (fun h => by
      obtain ⟨c, hc | hc⟩ := mem_iUnion.1 h
      exacts [(hoff' p hp c).1 hc, (hoff' p hp c).2 hc]) hn
    obtain rfl : n = 0 := le_antisymm hle hnn
    exact hn
  obtain ⟨-, hW, hφ, hhol⟩ := hu
  have havoid : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 →
      ∀ p ∈ D₀, p ∉ points (u z) := fun z _ p hp =>
    Stab.notMem_points_of_multiplicity_zero (fun c => (hoff' p hp c).1) (fun c => (hoff' p hp c).2)
      ⟨univ, isOpen_univ, fun _ _ => trivial, fun _ _ _ _ _ => rfl⟩ hW hhol
      (hφ.symm ▸ hmult p hp) z
  obtain ⟨z₀, hz₀, hstart⟩ : ∃ z₀ : ℂ, (z₀ = -Complex.I ∨ z₀ = Complex.I) ∧
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = z₀ → u z = SymmetricProductSpace.mk e := by
    rcases hq with rfl | rfl
    · exact ⟨_, Or.inl rfl, fun z hz => (hW.1 z hz).trans hg⟩
    · exact ⟨_, Or.inr rfl, fun z hz => (hW.2.1 z hz).trans hg⟩
  have hz₀b : z₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2
    (by rcases hz₀ with rfl | rfl <;> simp)
  obtain ⟨f, hfc, hfK, hfd, hfu, hfp⟩ := exists_components_of_avoids (isCompact_factor_image hF)
    hdisj (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin M.d → ℂ) StandardDisk.smulI u)
    he hz₀b hstart hdense havoid
  have hconst : ∀ (k : Fin M.d) (z : closedBall (0 : ℂ) 1), f k z = e k := fun k z => by
    have hedge : ∀ {c : Fin N} {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1),
        u ⟨w, hw⟩ ∈ torus (range ∘ M.curve c) → f k w ∈ circleSet (M.curve c) := fun hw h =>
      Surgery.mem_circleSet_of_mem_torus h (by rw [hfu]; exact mem_points_mk.2 ⟨k, rfl⟩)
    exact hno k (f k) z₀ hz₀ (hfc k) (hfK k) (hfd k)
      (hfp ⟨z₀, hz₀b⟩ e he (hstart ⟨z₀, hz₀b⟩ rfl) k)
      (fun w hw hre => hedge (mem_closedBall_zero_iff.2 hw.le) (hW.2.2.1 ⟨w, _⟩ hw hre))
      (fun w hw hre => hedge (mem_closedBall_zero_iff.2 hw.le) (hW.2.2.2 ⟨w, _⟩ hw hre)) z z.2
  obtain ⟨z, z', hzz⟩ := hne
  exact hzz ((hfu z).trans ((congrArg SymmetricProductSpace.mk
    (funext fun k => (hconst k z).trans (hconst k z').symm)).trans (hfu z').symm))

include hx hy hv hu in
/-- **Only the product.**  A triangle of the complex structure in a class that vanishes at the
test points is the product. -/
theorem eq_factors_of_zero {ψ : M.TriClass x y v}
    (hψ : ∀ p ∈ D₀, IsTriangleMultiplicity p ψ 0)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface M.d)}
    (hw : w ∈ triangleModuli 𝓘(ℝ, Fin M.d → ℂ) (fun _ => StandardDisk.smulI 0) ψ) : w = u := by
  have havoid := fun (z : closedBall (0 : ℂ) 1) (_ : ‖(z : ℂ)‖ < 1) p (hp : p ∈ D₀) =>
    notMem_points_of_multiplicity_zero (D := D₀) (fun p hp => hoff p hp i)
      (fun p hp => hoff p hp j) (fun p hp => hoff p hp l) hψ hw z hp
  obtain ⟨h, -, hsm, hhol⟩ := hw
  have hm : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, Ψ k z ∈ Ψ k '' closedBall 0 1 := fun k z hz =>
    mem_image_of_mem _ hz
  have hcm : (-Complex.I) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  obtain ⟨f, hfc, hfK, hfd, hfu, hfp⟩ := exists_components_of_avoids (isCompact_factor_image hF)
    hdisj ⟨hsm, hhol⟩ (p₀ := fun k => Ψ k (-Complex.I)) (fun k => hm k _ hcm) hcm
    (fun z hz => (h.1 z hz).trans hx) hdense havoid
  refine ContinuousMap.ext fun z => ?_
  rw [hfu z, hu z]
  refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
  have hpt : ∀ z : closedBall (0 : ℂ) 1, f k z ∈ points (w z) := fun z => by
    rw [hfu]
    exact mem_points_mk.2 ⟨k, rfl⟩
  refine (hF k).eqOn (f k) (hfc k) (hfK k) (hfd k)
    (fun z hz hre => Surgery.mem_circleSet_of_mem_torus
      (h.2.2.2.1 ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ hz hre) (hpt _))
    (fun z hz hre him => Surgery.mem_circleSet_of_mem_torus
      (h.2.2.2.2.1 ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ hz hre him) (hpt _))
    (fun z hz hre him => Surgery.mem_circleSet_of_mem_torus
      (h.2.2.2.2.2 ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ hz hre him) (hpt _)) (fun z hz => ?_) z.2
  have hzb : z ∈ closedBall (0 : ℂ) 1 := by rcases hz with rfl | rfl | rfl <;> simp
  refine hfp ⟨z, hzb⟩ _ (fun m => hm m z hzb) ?_ k
  rcases hz with rfl | rfl | rfl
  exacts [(h.1 _ rfl).trans hx, (h.2.1 _ rfl).trans hy, (h.2.2.1 _ rfl).trans hv]

end Test

include hF hT hdisj hx hy hv hu in
/-- **The odd count.**  When the basepoints are outside the factors, along families that tend to
the complex structure the triangles of index zero in the classes that vanish where that of the
product does are eventually odd in number. -/
theorem hasOddCountAt_factors {ψ : M.TriClass x y v}
    (huψ : u ∈ triangleModuli 𝓘(ℝ, Fin M.d → ℂ) (fun _ => StandardDisk.smulI 0) ψ)
    (hzero : ∀ p, (∀ k, p ∉ Ψ k '' closedBall 0 1) → IsTriangleMultiplicity p ψ 0)
    (hw : ∀ m k, M.w m ∉ Ψ k '' closedBall 0 1) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hadm : M.IsAdmissible) (Δ : MultiAnalyticData M) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 < r)
    (hr' : r ≠ ⊤)
    (hfred : HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 r)
    (hindex : HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 r) :
    Surgery.HasOddCountAt Δ i j l x.1 y.1 v.1
      {p | (∀ m, p ∉ circleSet (M.curve m)) ∧ IsTriangleMultiplicity p ψ 0} := by
  intro J hJ hlim K hfam hK
  set D₀ : Set M.Surface := {p | (∀ m, p ∉ circleSet (M.curve m)) ∧ IsTriangleMultiplicity p ψ 0}
  have hoff : ∀ p ∈ D₀, ∀ m, p ∉ circleSet (M.curve m) := fun p hp => hp.1
  have hopen : IsOpen (⋃ k, Ψ k '' closedBall 0 1)ᶜ :=
    (isClosed_iUnion_of_finite fun k => (isCompact_factor_image hF k).isClosed).isOpen_compl
  have hdense : (⋃ k, Ψ k '' closedBall 0 1)ᶜ ⊆ closure D₀ := fun q hq =>
    closure_mono (fun p hp => by
      exact ⟨fun m h => hp.2 (mem_iUnion.2 ⟨m, h⟩),
        hzero p fun k hk => hp.1 (mem_iUnion.2 ⟨k, hk⟩)⟩)
      ((M.dense_compl_curves.open_subset_closure_inter hopen) hq)
  have hw₀ : range M.w ⊆ D₀ := by
    rintro _ ⟨m, rfl⟩
    exact ⟨fun c h => M.w_notMem_familySet m (mem_iUnion.2 ⟨c, h⟩), hzero _ (hw m)⟩
  have hoff' : ∀ q ∈ D₀, ∀ k, q ∉ range (M.curve i k) ∧ q ∉ range (M.curve j k) ∧
      q ∉ range (M.curve l k) := fun q hq k =>
    ⟨fun h => hq.1 i (mem_iUnion.2 ⟨k, h⟩), fun h => hq.1 j (mem_iUnion.2 ⟨k, h⟩),
      fun h => hq.1 l (mem_iUnion.2 ⟨k, h⟩)⟩
  have huniq : {w | ∃ c : M.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) ∧
      w ∈ triangleModuli 𝓘(ℝ, Fin M.d → ℂ) (fun _ => StandardDisk.smulI 0) c} = {u} :=
    eq_singleton_iff_unique_mem.2 ⟨⟨ψ, fun q hq => hq.2, huψ⟩, fun w ⟨c, hc, hwc⟩ =>
      eq_factors_of_zero hF hdisj hx hy hv hu hoff hdense hc hwc⟩
  have hm : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, Ψ k z ∈ Ψ k '' closedBall 0 1 := fun k z hz =>
    mem_image_of_mem _ hz
  obtain ⟨hW, -⟩ := id huψ
  choose h O χ w σa σb σc La Lb Lc mx my hχ hwc hwO hhw hLac hLcc hLbc ha hc hb hmx hmy hmv
    using hT
  have hcirc : ∀ s : ℝ, Complex.exp (s * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I s).le
  have himg : ∀ k, (h k ∘ w k) '' closedBall 0 1 ⊆ Ψ k '' closedBall 0 1 := fun k =>
    image_subset_iff.2 fun z hz => ⟨z, hz, (hhw k z hz).symm⟩
  exact Δ.eventually_odd_immersedTriangle hij hjl hil hr hr' hfred hindex hW hw₀ hoff' huniq hJ
    hlim hfam hK hχ hwc hwO (fun k k' hkk => (hdisj hkk).mono (himg k) (himg k'))
    (fun z => (hu z).trans (congrArg _ (funext fun k => (hhw k z z.2).symm)))
    (hasPositiveDiscsAt_factors hF hdisj hoff hdense (fun k => hm k _ (by simp)) hx
      fun k => (hF k).noDisc_x)
    (hasPositiveDiscsAt_factors hF hdisj hoff hdense (fun k => hm k _ (by simp)) hy
      fun k => (hF k).noDisc_y)
    (hasPositiveDiscsAt_factors hF hdisj hoff hdense (fun k => hm k _ (by simp)) hv
      fun k => (hF k).noDisc_v)
    (Δ.exists_bound_of_isAdmissible hadm hij hjl hil hw₀ x y v) 1 1 1
    (σa := fun s k => σa k s) (σb := fun s k => σb k s) (σc := fun s k => σc k s)
    (La := fun s k => La k s) (Lb := fun s k => Lb k s) (Lc := fun s k => Lc k s)
    (fun s hs k => (ha k s hs).1.trans (hhw k _ (hcirc s)).symm)
    (fun s hs k => (hc k s hs).1.trans (hhw k _ (hcirc s)).symm)
    (fun s hs k => (hb k s hs).1.trans (hhw k _ (hcirc s)).symm) hLac hLcc hLbc
    (fun s hs k => (ha k s hs).2) (fun s hs k => (hc k s hs).2) (fun s hs k => (hb k s hs).2)
    hmx hmy hmv fun _ => rfl

end FurtherProofs.RationalSurgery.FloerAnalysis

end
