/-
The Levi-Civita connection and the curvature of a product of Riemannian manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProductFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Riemann

/-!
# The Levi-Civita connection of a product

In the gauges of a product of two Riemannian manifolds the Levi-Civita connection and the curvature
consist of two blocks, which are those of the factors.

## Main results

* `FurtherProofs.InstantonKnot.mfderiv_mlieBracket_of_eventually`: related fields have related
  brackets.
* `FurtherProofs.InstantonKnot.MetricFrame.prod_connection_castAdd`,
  `FurtherProofs.InstantonKnot.MetricFrame.prod_connection_natAdd`: the connection.
* `FurtherProofs.InstantonKnot.MetricFrame.prod_riemann_castAdd_castAdd`,
  `FurtherProofs.InstantonKnot.MetricFrame.prod_riemann_castAdd_natAdd`,
  `FurtherProofs.InstantonKnot.MetricFrame.prod_riemann_natAdd_natAdd`: the curvature.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {m n : ℕ}
  {p : M × N}

section Frame

variable (e : Fin m → (x : M) → TangentSpace I x) (e' : Fin n → (y : N) → TangentSpace I' y)

private theorem productFrame_eq (i : Fin (m + n)) (p : M × N) :
    productFrame e e' i p = ((Fin.append e 0 i p.1 : E), (Fin.append 0 e' i p.2 : E')) := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [productFrame_castAdd, Fin.append_left]
    rfl
  · simp only [productFrame_natAdd, Fin.append_right]
    rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivatives of a function of the first component. -/
theorem frameDeriv_productFrame_comp_fst {f : M → V} (hf : MDifferentiableAt I 𝓘(ℝ, V) f p.1)
    (i : Fin (m + n)) : frameDeriv (productFrame e e') i (fun q => f q.1) p =
      Fin.append (fun i => frameDeriv e i f p.1) 0 i := by
  have h := hf.comp p (mdifferentiableAt_fst (I := I) (I' := I'))
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact frameDeriv_productFrame_castAdd h i
  · rw [Fin.append_right]
    exact (frameDeriv_productFrame_natAdd h j).trans (frameDeriv_fun_const e' j (f p.1) p.2)

/-- The derivatives of a function of the second component. -/
theorem frameDeriv_productFrame_comp_snd {f : N → V} (hf : MDifferentiableAt I' 𝓘(ℝ, V) f p.2)
    (i : Fin (m + n)) : frameDeriv (productFrame e e') i (fun q => f q.2) p =
      Fin.append 0 (fun i => frameDeriv e' i f p.2) i := by
  have h := hf.comp p (mdifferentiableAt_snd (I := I) (I' := I'))
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact (frameDeriv_productFrame_castAdd h i).trans (frameDeriv_fun_const e i (f p.2) p.1)
  · rw [Fin.append_right]
    exact frameDeriv_productFrame_natAdd h j

private theorem frameDeriv_congr {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) (i : Fin m) :
    frameDeriv e i f x = frameDeriv e i g x :=
  congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h.mfderiv_eq

end Frame

variable [IsManifold I ∞ M] [IsManifold I' ∞ N]

private theorem contMDiffAt_append {x : M} {e : Fin m → (x : M) → TangentSpace I x}
    {e' : Fin n → (x : M) → TangentSpace I x}
    (h : ∀ i, ContMDiffAt I I.tangent ∞ (fun x => (⟨x, e i x⟩ : TangentBundle I M)) x)
    (h' : ∀ i, ContMDiffAt I I.tangent ∞ (fun x => (⟨x, e' i x⟩ : TangentBundle I M)) x)
    (i : Fin (m + n)) : ContMDiffAt I I.tangent ∞
      (fun x => (⟨x, Fin.append e e' i x⟩ : TangentBundle I M)) x := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using h i
  · simpa only [Fin.append_right] using h' j

private theorem contMDiffAt_zero (x : M) {ι : Type*} (i : ι) : ContMDiffAt I I.tangent ∞
    (fun x => (⟨x, (0 : ι → (x : M) → TangentSpace I x) i x⟩ : TangentBundle I M)) x :=
  (Bundle.contMDiff_zeroSection ℝ (TangentSpace I (M := M))).contMDiffAt

/-- The coefficients of a vector in the frames of the factors. -/
private theorem coeff_productFrame {e : Fin m → (x : M) → TangentSpace I x}
    {e' : Fin n → (y : N) → TangentSpace I' y}
    {s : Fin (m + n) → (p : M × N) → TangentSpace (I.prod I') p} {U : Set M} {U' : Set N}
    {W : Set (M × N)} (h : IsLocalFrameOn (I.prod I') (E × E') ∞ s W)
    (he : IsLocalFrameOn I E ∞ e U) (he' : IsLocalFrameOn I' E' ∞ e' U')
    (hs : s = productFrame e e') (hp : p ∈ W) (hp1 : p.1 ∈ U) (hp2 : p.2 ∈ U')
    (v : (p : M × N) → TangentSpace (I.prod I') p) :
    (∀ a, h.coeff (Fin.castAdd n a) p (v p) = he.coeff a p.1 (v p : E × E').1) ∧
      ∀ b, h.coeff (Fin.natAdd m b) p (v p) = he'.coeff b p.2 (v p : E × E').2 := by
  subst hs
  have h1 := (h.coeff_sum_eq v hp).trans (sum_smul_productFrame _ p)
  generalize v p = w at h1 ⊢
  exact ⟨fun a => ((congrArg (fun w : E × E' => he.coeff a p.1 w.1) h1).trans
      (he.coeff_sum_smul hp1 _ a)).symm,
    fun b => ((congrArg (fun w : E × E' => he'.coeff b p.2 w.2) h1).trans
      (he'.coeff_sum_smul hp2 _ b)).symm⟩

namespace MetricFrame

/-- The gauges of a product. -/
theorem prod_gauge (T : MetricFrame I M m) (T' : MetricFrame I' N n) (k : T.Index × T'.Index) :
    (T.prod T').gauge k = productFrame (T.gauge k.1) (T'.gauge k.2) := by
  funext i p
  refine (sum_smul_productFrame _ p).trans ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [prod, productTurn_castAdd_castAdd, productTurn_castAdd_natAdd, productFrame_castAdd]
    refine Prod.ext rfl ?_
    show ∑ b, (0 : ℝ) • (T'.frame b p.2 : E') = 0
    exact Finset.sum_eq_zero fun b _ => zero_smul ℝ (T'.frame b p.2 : E')
  · simp only [prod, productTurn_natAdd_castAdd, productTurn_natAdd_natAdd, productFrame_natAdd]
    refine Prod.ext ?_ rfl
    show ∑ a, (0 : ℝ) • (T.frame a p.1 : E) = 0
    exact Finset.sum_eq_zero fun a _ => zero_smul ℝ (T.frame a p.1 : E)

theorem riemann_swap (T : MetricFrame I M m) (k : T.Index) (i j : Fin m) (x : M) :
    T.riemann k i j x = -T.riemann k j i x := by
  ext a l
  simp only [riemann, Matrix.neg_apply, T.bracket_swap k i j, Finset.sum_sub_distrib, neg_mul,
    Finset.sum_neg_distrib]
  ring

/-- The curvature vanishes where the frame of a gauge is parallel. -/
theorem riemann_eq_zero (T : MetricFrame I M m) {k : T.Index} {x : M} (hk : x ∈ T.source k)
    (h : ∀ y ∈ T.source k, ∀ i j l, T.connection k i y j l = 0) (i j : Fin m) :
    T.riemann k i j x = 0 := by
  have h1 {y : M} (hy : y ∈ T.source k) (i j l) : T.leviCivita k i j l y = 0 := by
    rw [← T.sum_turn_mul_connection]
    exact Finset.sum_eq_zero fun b _ => mul_eq_zero_of_right _ (h y hy b j l)
  have h2 (s i j l) : frameDeriv (T.gauge k) s (T.leviCivita k i j l) x = 0 :=
    (frameDeriv_congr _ (Filter.eventuallyEq_of_mem ((T.isOpen_source k).mem_nhds hk)
      fun y hy => h1 hy i j l) s).trans (frameDeriv_fun_const _ _ _ _)
  ext a l
  simp [riemann, h2, h1 hk]

end MetricFrame

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [FiniteDimensional ℝ E']
  [BoundarylessManifold I' N]

/-- **Related fields have related brackets.** -/
theorem mfderiv_mlieBracket_of_eventually {π : M → N} {x : M} (hπ : ContMDiffAt I I' 2 π x)
    {ι : Type*} {X : ι → (x : M) → TangentSpace I x} {Y : ι → (y : N) → TangentSpace I' y}
    (hX : ∀ i, ContMDiffAt I I.tangent ∞ (fun x => (⟨x, X i x⟩ : TangentBundle I M)) x)
    (hY : ∀ i, ContMDiffAt I' I'.tangent ∞ (fun y => (⟨y, Y i y⟩ : TangentBundle I' N)) (π x))
    (h : ∀ i, ∀ᶠ z in 𝓝 x, mfderiv I I' π z (X i z) = Y i (π z)) (i j : ι) :
    mfderiv I I' π x (VectorField.mlieBracket I (X i) (X j) x) =
      VectorField.mlieBracket I' (Y i) (Y j) (π x) := by
  have h1 : IsManifold I 2 M := IsManifold.of_le (n := ∞) ENat.LEInfty.out
  have h2 : IsManifold I' 2 N := IsManifold.of_le (n := ∞) ENat.LEInfty.out
  set φ := extChartAt I' (π x)
  have hφ : ContMDiffAt I' 𝓘(ℝ, E') 2 φ (π x) := contMDiffAt_extChartAt
  -- the derivatives of the coordinates
  have hc {f : N → E'} {z : M} (hf : MDifferentiableAt I' 𝓘(ℝ, E') f (π z))
      (hz : MDifferentiableAt I I' π z) {i : ι} (hi : mfderiv I I' π z (X i z) = Y i (π z)) :
      frameDeriv X i (f ∘ π) z = frameDeriv Y i f (π z) := by
    rw [frameDeriv, mfderiv_comp z hf hz, frameDeriv, ← hi]
    rfl
  have hd (i : ι) : frameDeriv X i (φ ∘ π) =ᶠ[𝓝 x] frameDeriv Y i φ ∘ π := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hπ, hπ.continuousAt.eventually
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hφ), h i] with z h3 h4 h5
    exact hc (h4.mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp)) h5
  have hdd (i j : ι) : frameDeriv X i (frameDeriv X j (φ ∘ π)) x =
      frameDeriv Y i (frameDeriv Y j φ) (π x) :=
    (congrArg (fun L : TangentSpace I x →L[ℝ] E' => L (X i x)) (hd j).mfderiv_eq).trans
      (hc (mdifferentiableAt_frameDeriv (hY j) hφ) (hπ.mdifferentiableAt (by simp))
        (h i).self_of_nhds)
  have h3 := mfderiv_mlieBracket_apply_of_contMDiffAt hX i j (hφ.comp x hπ)
  rw [hdd, hdd, ← mfderiv_mlieBracket_apply_of_contMDiffAt hY i j hφ,
    mfderiv_comp x (hφ.mdifferentiableAt (by simp)) (hπ.mdifferentiableAt (by simp))] at h3
  exact (isInvertible_mfderiv_extChartAt (I := I') (mem_extChartAt_source (π x))).injective h3

namespace MetricFrame

variable (T : MetricFrame I M m) (T' : MetricFrame I' N n) {k : T.Index × T'.Index}
  (hk : p ∈ (T.prod T').source k)
include hk

/-- The components of the brackets of the gauges of a product. -/
private theorem mlieBracket_prod_gauge (i j : Fin (m + n)) :
    (VectorField.mlieBracket (I.prod I') ((T.prod T').gauge k i) ((T.prod T').gauge k j) p :
      E × E') =
      (VectorField.mlieBracket I (Fin.append (T.gauge k.1) 0 i) (Fin.append (T.gauge k.1) 0 j) p.1,
        VectorField.mlieBracket I' (Fin.append 0 (T'.gauge k.2) i) (Fin.append 0 (T'.gauge k.2) j)
          p.2) := by
  have h (i : Fin (m + n)) := ((T.prod T').isLocalFrameOn_gauge k).contMDiffAt
    ((T.prod T').isOpen_source k) hk i
  have h1 (i : Fin m) := (T.isLocalFrameOn_gauge k.1).contMDiffAt (T.isOpen_source k.1) hk.1 i
  have h2 (j : Fin n) := (T'.isLocalFrameOn_gauge k.2).contMDiffAt (T'.isOpen_source k.2) hk.2 j
  have h0 (i : Fin (m + n)) (z : M × N) :=
    (congrFun (congrFun (T.prod_gauge T' k) i) z).trans (productFrame_eq _ _ i z)
  have h3 := mfderiv_mlieBracket_of_eventually (π := (Prod.fst : M × N → M)) contMDiffAt_fst h
    (contMDiffAt_append h1 (contMDiffAt_zero p.1))
    (fun i => .of_forall fun z => by rw [mfderiv_fst]; exact congrArg Prod.fst (h0 i z)) i j
  have h4 := mfderiv_mlieBracket_of_eventually (π := (Prod.snd : M × N → N)) contMDiffAt_snd h
    (contMDiffAt_append (contMDiffAt_zero p.2) h2)
    (fun i => .of_forall fun z => by rw [mfderiv_snd]; exact congrArg Prod.snd (h0 i z)) i j
  rw [mfderiv_fst] at h3
  rw [mfderiv_snd] at h4
  exact Prod.ext h3 h4

private theorem prod_bracket (i j : Fin (m + n)) :
    (∀ a, (T.prod T').bracket k i j (Fin.castAdd n a) p = (T.isLocalFrameOn_gauge k.1).coeff a p.1
      (VectorField.mlieBracket I (Fin.append (T.gauge k.1) 0 i)
        (Fin.append (T.gauge k.1) 0 j) p.1)) ∧
      ∀ b, (T.prod T').bracket k i j (Fin.natAdd m b) p = (T'.isLocalFrameOn_gauge k.2).coeff b p.2
        (VectorField.mlieBracket I' (Fin.append 0 (T'.gauge k.2) i)
          (Fin.append 0 (T'.gauge k.2) j) p.2) := by
  have h := coeff_productFrame ((T.prod T').isLocalFrameOn_gauge k) (T.isLocalFrameOn_gauge k.1)
    (T'.isLocalFrameOn_gauge k.2) (T.prod_gauge T' k) hk hk.1 hk.2
    (VectorField.mlieBracket (I.prod I') ((T.prod T').gauge k i) ((T.prod T').gauge k j))
  have h' := T.mlieBracket_prod_gauge T' hk i j
  exact ⟨fun a => (h.1 a).trans (congrArg (fun w : E × E' =>
      (T.isLocalFrameOn_gauge k.1).coeff a p.1 w.1) h'), fun b => (h.2 b).trans
    (congrArg (fun w : E × E' => (T'.isLocalFrameOn_gauge k.2).coeff b p.2 w.2) h')⟩

/-- The brackets of the gauges of a product with fields of the first factor. -/
theorem prod_bracket_castAdd (i : Fin m) (j l : Fin (m + n)) :
    (T.prod T').bracket k (Fin.castAdd n i) j l p =
      productTurn (Matrix.of fun j l => T.bracket k.1 i j l p.1) 0 j l := by
  have h := T.prod_bracket T' hk
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp only [h] <;> simp [bracket]

/-- The brackets of the gauges of a product with fields of the second factor. -/
theorem prod_bracket_natAdd (i : Fin n) (j l : Fin (m + n)) :
    (T.prod T').bracket k (Fin.natAdd m i) j l p =
      productTurn 0 (Matrix.of fun j l => T'.bracket k.2 i j l p.2) j l := by
  have h := T.prod_bracket T' hk
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp only [h] <;> simp [bracket]

theorem prod_leviCivita_castAdd (i : Fin m) (j l : Fin (m + n)) :
    (T.prod T').leviCivita k (Fin.castAdd n i) j l p =
      productTurn (Matrix.of fun j l => T.leviCivita k.1 i j l p.1) 0 j l := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
    simp [leviCivita, T.prod_bracket_castAdd T' hk, T.prod_bracket_natAdd T' hk]

theorem prod_leviCivita_natAdd (i : Fin n) (j l : Fin (m + n)) :
    (T.prod T').leviCivita k (Fin.natAdd m i) j l p =
      productTurn 0 (Matrix.of fun j l => T'.leviCivita k.2 i j l p.2) j l := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
    simp [leviCivita, T.prod_bracket_castAdd T' hk, T.prod_bracket_natAdd T' hk]

/-- **The connection of a product** along the first factor. -/
theorem prod_connection_castAdd (i : Fin m) :
    (T.prod T').connection k (Fin.castAdd n i) p = productTurn (T.connection k.1 i p.1) 0 := by
  have h : (T.prod T').turn k p = productTurn (T.turn k.1 p.1) (T'.turn k.2 p.2) := rfl
  ext j l
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
    simp [connection, Fin.sum_univ_add, h, T.prod_leviCivita_castAdd T' hk,
      T.prod_leviCivita_natAdd T' hk]

/-- **The connection of a product** along the second factor. -/
theorem prod_connection_natAdd (i : Fin n) :
    (T.prod T').connection k (Fin.natAdd m i) p = productTurn 0 (T'.connection k.2 i p.2) := by
  have h : (T.prod T').turn k p = productTurn (T.turn k.1 p.1) (T'.turn k.2 p.2) := rfl
  ext j l
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
    simp [connection, Fin.sum_univ_add, h, T.prod_leviCivita_castAdd T' hk,
      T.prod_leviCivita_natAdd T' hk]

private theorem frameDeriv_leviCivita_castAdd (s : Fin (m + n)) (i : Fin m) (j l : Fin (m + n)) :
    frameDeriv ((T.prod T').gauge k) s ((T.prod T').leviCivita k (Fin.castAdd n i) j l) p =
      Fin.append (fun s => productTurn (Matrix.of fun j l =>
        frameDeriv (T.gauge k.1) s (T.leviCivita k.1 i j l) p.1) 0 j l) 0 s := by
  have h1 : (T.prod T').leviCivita k (Fin.castAdd n i) j l =ᶠ[𝓝 p] fun q =>
      productTurn (Matrix.of fun j l => T.leviCivita k.1 i j l q.1) 0 j l := by
    filter_upwards [((T.prod T').isOpen_source k).mem_nhds hk] with q hq
    exact T.prod_leviCivita_castAdd T' hq i j l
  have h2 (j l : Fin m) := frameDeriv_productFrame_comp_fst (T.gauge k.1) (T'.gauge k.2)
    ((T.contMDiffAt_leviCivita hk.1 i j l).mdifferentiableAt (by simp)) s
  rw [frameDeriv_congr _ h1, prod_gauge]
  revert h2
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
    refine Fin.addCases (fun s => ?_) (fun s => ?_) s <;> intro h2 <;>
    simp [h2, frameDeriv_fun_const]

private theorem frameDeriv_leviCivita_natAdd (s : Fin (m + n)) (i : Fin n) (j l : Fin (m + n)) :
    frameDeriv ((T.prod T').gauge k) s ((T.prod T').leviCivita k (Fin.natAdd m i) j l) p =
      Fin.append 0 (fun s => productTurn 0 (Matrix.of fun j l =>
        frameDeriv (T'.gauge k.2) s (T'.leviCivita k.2 i j l) p.2) j l) s := by
  have h1 : (T.prod T').leviCivita k (Fin.natAdd m i) j l =ᶠ[𝓝 p] fun q =>
      productTurn 0 (Matrix.of fun j l => T'.leviCivita k.2 i j l q.2) j l := by
    filter_upwards [((T.prod T').isOpen_source k).mem_nhds hk] with q hq
    exact T.prod_leviCivita_natAdd T' hq i j l
  have h2 (j l : Fin n) := frameDeriv_productFrame_comp_snd (T.gauge k.1) (T'.gauge k.2)
    ((T'.contMDiffAt_leviCivita hk.2 i j l).mdifferentiableAt (by simp)) s
  rw [frameDeriv_congr _ h1, prod_gauge]
  revert h2
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
    refine Fin.addCases (fun s => ?_) (fun s => ?_) s <;> intro h2 <;>
    simp [h2, frameDeriv_fun_const]

/-- **The curvature of a product** on two vectors of the first factor. -/
theorem prod_riemann_castAdd_castAdd (i j : Fin m) :
    (T.prod T').riemann k (Fin.castAdd n i) (Fin.castAdd n j) p =
      productTurn (T.riemann k.1 i j p.1) 0 := by
  ext a l
  refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;>
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
    simp [riemann, Fin.sum_univ_add, T.frameDeriv_leviCivita_castAdd T' hk,
      T.prod_leviCivita_castAdd T' hk, T.prod_bracket_castAdd T' hk]

/-- **The curvature of a product** on two vectors of the second factor. -/
theorem prod_riemann_natAdd_natAdd (i j : Fin n) :
    (T.prod T').riemann k (Fin.natAdd m i) (Fin.natAdd m j) p =
      productTurn 0 (T'.riemann k.2 i j p.2) := by
  ext a l
  refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;>
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
    simp [riemann, Fin.sum_univ_add, T.frameDeriv_leviCivita_natAdd T' hk,
      T.prod_leviCivita_natAdd T' hk, T.prod_bracket_natAdd T' hk]

/-- **The curvature of a product** vanishes on vectors of different factors. -/
theorem prod_riemann_castAdd_natAdd (i : Fin m) (j : Fin n) :
    (T.prod T').riemann k (Fin.castAdd n i) (Fin.natAdd m j) p = 0 := by
  ext a l
  refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;>
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
    simp [riemann, Fin.sum_univ_add, T.frameDeriv_leviCivita_natAdd T' hk,
      T.frameDeriv_leviCivita_castAdd T' hk, T.prod_leviCivita_castAdd T' hk,
      T.prod_leviCivita_natAdd T' hk, T.prod_bracket_castAdd T' hk]

end MetricFrame

end FurtherProofs.InstantonKnot
