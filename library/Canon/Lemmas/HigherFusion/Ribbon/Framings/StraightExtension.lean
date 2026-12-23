import Canon.Lemmas.HigherFusion.Ribbon.Framings.PathExtension
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Straight

/-!
# Extension of straightenings

The matrices that straighten a family of constructible bundles over a closed set of parameters
extend to matrices that straighten the whole family.  Over each stratum they are given on the faces
of the unzip and over the closed set, and paths of matrices to the identity extend.

## Main results

* `HigherFusion.ConstructibleBundle.exists_isStraightening`
-/

open Set
open scoped Matrix unitInterval

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face lower lower_mem_face)

/-- Paths of matrices on finitely many closed sets that agree where these meet extend to the whole
space. -/
theorem exists_matrixPath_extension_iUnion {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.MetrizableSpace Z] {ι : Type*} [Finite ι] {S : ι → Set Z}
    (hS : ∀ i, IsClosed (S i)) {n : ℕ} {V : ι → Z → I → Matrix (Fin n) (Fin n) ℝ}
    (hV : ∀ i, ContinuousOn ↿(V i) (S i ×ˢ univ)) (hVV : ∀ i k, ∀ w ∈ S i, w ∈ S k → V i w = V k w)
    (h1 : ∀ i, ∀ w ∈ S i, V i w 1 = 1) (hdet : ∀ i, ∀ w ∈ S i, ∀ t, 0 < t → 0 < (V i w t).det) :
    ∃ K : Z → I → Matrix (Fin n) (Fin n) ℝ, Continuous ↿K ∧ (∀ i, ∀ w ∈ S i, K w = V i w) ∧
      (∀ w, K w 1 = 1) ∧ ∀ w t, 0 < t ∨ (∀ i, w ∉ S i) → 0 < (K w t).det := by
  classical
  let K₀ : Z → I → Matrix (Fin n) (Fin n) ℝ := fun w =>
    if h : ∃ i, w ∈ S i then V h.choose w else 0
  have hK₀ : ∀ i, ∀ w ∈ S i, K₀ w = V i w := fun i w hi => by
    have h : ∃ i, w ∈ S i := ⟨i, hi⟩
    exact (dif_pos h).trans (hVV _ _ w h.choose_spec hi)
  have hc : ContinuousOn ↿K₀ ((⋃ i, S i) ×ˢ univ) := by
    rw [iUnion_prod_const]
    exact (locallyFinite_of_finite _).continuousOn_iUnion (fun i => (hS i).prod isClosed_univ)
      fun i => (hV i).congr fun z hz => congrFun (hK₀ i z.1 hz.1) z.2
  obtain ⟨K, hK, hKS, hK1, hKd⟩ := exists_matrixPath_extension (isClosed_iUnion_of_finite hS) hc
    (fun w hw => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hw
      exact (congrFun (hK₀ i w hi) 1).trans (h1 i w hi))
    fun w hw t ht => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hw
      exact hK₀ i w hi ▸ hdet i w hi t ht
  exact ⟨K, hK, fun i w hi => (hKS w (mem_iUnion.2 ⟨i, hi⟩)).trans (hK₀ i w hi), hK1, fun w t h =>
    hKd w t (h.imp_right fun h hw => (mem_iUnion.1 hw).elim h)⟩

namespace ConstructibleBundle

variable {P : ParameterSpace} {n : ℕ} (X : ConstructibleBundle P n)

/-- The matrices `K` straighten the homotopies of frames of the constructible bundle `X` over the
stratum `j` and over the parameters in `A`. -/
structure IsStraighteningAt (A : Set P.Point) (K : ∀ j : Fin (n + 1),
    (P.prod (cube j)).Points (X.unzip j).dim → I → Matrix (Fin 3) (Fin 3) ℝ) (j : Fin (n + 1)) :
    Prop where
  continuousOn : ContinuousOn (fun z : (P.prod (cube j)).Points (X.unzip j).dim × I =>
    K j z.1 z.2) ({w ∈ (X.unzip j).space | w.2.1 ∈ A} ×ˢ univ)
  apply_one : ∀ w ∈ (X.unzip j).space, w.2.1 ∈ A → K j w 1 = 1
  det_pos : ∀ w ∈ (X.unzip j).space, w.2.1 ∈ A → ∀ t, 0 < t → 0 < (K j w t).det
  injOn : ∀ w ∈ (X.unzip j).space, w.2.1 ∈ A → w.2 ∈ overStratum P j →
    InjOn (fun v => K j w 0 *ᵥ ((X.unzip j).frame w *ᵥ v)) ((X.unzip j).shape.tangent w)
  link : ∀ (i : Fin (n + 1)) (h : i ≤ j), ∀ w ∈ (X.unzip j).space, w.2.1 ∈ A → w.2.2 ∈ face i j →
    ∀ t, K i (X.link i j h w, w.2.1, lower h w.2.2) t * X.frame i j h w t = K j w t

variable {X} {A : Set P.Point} {K : ∀ j : Fin (n + 1),
    (P.prod (cube j)).Points (X.unzip j).dim → I → Matrix (Fin 3) (Fin 3) ℝ} {i j k : Fin (n + 1)}

/-- Only the values at the points of the lower unzips over `A` matter. -/
theorem IsStraighteningAt.congr (h : X.IsStraighteningAt A K j) {K' : ∀ j : Fin (n + 1),
    (P.prod (cube j)).Points (X.unzip j).dim → I → Matrix (Fin 3) (Fin 3) ℝ}
    (e : ∀ i ≤ j, ∀ w ∈ (X.unzip i).space, w.2.1 ∈ A → K' i w = K i w) :
    X.IsStraighteningAt A K' j where
  continuousOn := h.continuousOn.congr fun z hz => congrFun (e j le_rfl z.1 hz.1.1 hz.1.2) z.2
  apply_one w hw hA := e j le_rfl w hw hA ▸ h.apply_one w hw hA
  det_pos w hw hA := e j le_rfl w hw hA ▸ h.det_pos w hw hA
  injOn w hw hA := e j le_rfl w hw hA ▸ h.injOn w hw hA
  link i hij w hw hA hi t := by
    have hm : (X.link i j hij w, w.2.1, lower hij w.2.2) ∈ (X.unzip i).space :=
      (X.isFramedMap i j hij).mapsTo w hw hi
    rw [e j le_rfl w hw hA, e i hij _ hm hA]
    exact h.link i hij w hw hA hi t

/-- The matrices that those over a lower stratum prescribe on the face towards it. -/
def faceMatrix (X : ConstructibleBundle P n) (K : ∀ j : Fin (n + 1),
    (P.prod (cube j)).Points (X.unzip j).dim → I → Matrix (Fin 3) (Fin 3) ℝ) (h : i ≤ j)
    (w : (P.prod (cube j)).Points (X.unzip j).dim) (t : I) : Matrix (Fin 3) (Fin 3) ℝ :=
  K i (X.link i j h w, w.2.1, lower h w.2.2) t * X.frame i j h w t

/-- The matrices prescribed by two lower strata agree. -/
theorem IsStraighteningAt.faceMatrix_eq (hj : X.IsStraighteningAt univ K j) (h : i ≤ j) (h' : j ≤ k)
    {w : (P.prod (cube k)).Points (X.unzip k).dim} (hw : w ∈ (X.unzip k).space)
    (hi : w.2.2 ∈ face i k) (hwj : w.2.2 ∈ face j k) :
    faceMatrix X K (h.trans h') w = faceMatrix X K h' w := by
  have hm : (X.link j k h' w, w.2.1, lower h' w.2.2) ∈ (X.unzip j).space :=
    (X.isFramedMap j k h').mapsTo w hw hwj
  have h₁ := X.trans i j k h h' w hw hi hwj
  funext t
  have h₂ := hj.link i h _ hm (mem_univ _) (lower_mem_face h' hi) t
  simp only [faceMatrix]
  rw [← h₁.2, ← mul_assoc, ← h₂, h₁.1]
  rfl

/-- The prescribed matrices are continuous. -/
theorem IsStraighteningAt.continuousOn_faceMatrix (hi : X.IsStraighteningAt univ K i) (h : i ≤ j) :
    ContinuousOn (fun z : (P.prod (cube j)).Points (X.unzip j).dim × I =>
      faceMatrix X K h z.1 z.2) ({w ∈ (X.unzip j).space | w.2.2 ∈ face i j} ×ˢ univ) := by
  have hf := X.isFramedMap i j h
  have hlow : Continuous (lower (i := (i : ℕ)) h) := continuous_pi fun k => continuous_apply _
  have hm : MapsTo (fun z : (P.prod (cube j)).Points (X.unzip j).dim × I =>
      ((X.link i j h z.1, z.1.2.1, lower h z.1.2.2), z.2))
        ({w ∈ (X.unzip j).space | w.2.2 ∈ face i j} ×ˢ univ)
          ({w ∈ (X.unzip i).space | w.2.1 ∈ (univ : Set P.Point)} ×ˢ univ) :=
    fun z hz => ⟨⟨hf.mapsTo z.1 hz.1.1 hz.1.2, mem_univ _⟩, hz.2⟩
  refine ContinuousOn.mul (hi.continuousOn.comp ?_ hm) hf.continuousOn
  exact ((hf.continuousOn_map.comp continuous_fst.continuousOn fun z hz => hz.1).prodMk
    (by fun_prop)).prodMk continuous_snd.continuousOn

/-- Matrices that straighten a family over the lower strata, and over a closed set of parameters
also over the stratum `j`, extend to all of this stratum. -/
theorem IsStraighteningAt.exists_extension (hA : IsClosed A) (hj : X.IsStraighteningAt A K j)
    (hK : ∀ i < j, X.IsStraighteningAt univ K i) :
    ∃ K' : (P.prod (cube j)).Points (X.unzip j).dim → I → Matrix (Fin 3) (Fin 3) ℝ,
      X.IsStraighteningAt univ (Function.update K j K') j ∧
        ∀ w ∈ (X.unzip j).space, w.2.1 ∈ A → K' w = K j w := by
  have : TopologicalSpace.MetrizableSpace (P.prod (cube j)).Point :=
    (Function.LeftInverse.isEmbedding (P.prod (cube j)).retract_vec
      (P.prod (cube j)).continuous_retract (P.prod (cube j)).continuous_vec).metrizableSpace
  let Z := (X.unzip j).space
  let s (i : Fin j) : Fin (n + 1) := ⟨i, i.2.trans j.2⟩
  have hs (i : Fin j) : s i < j := i.2
  -- the closed sets where the matrices are given, and these matrices
  let S : Option (Fin j) → Set Z := fun o => o.elim {w | w.1.2.1 ∈ A} fun i => {w | w.1.2.2 i = 0}
  let V (o : Option (Fin j)) (w : Z) : I → Matrix (Fin 3) (Fin 3) ℝ :=
    o.elim (K j w.1) fun i => faceMatrix X K (hs i).le w.1
  have hface {i : Fin j} {w : Z} (h0 : w ∈ S (some i)) : w.1.2.2 ∈ face (s i) j :=
    ⟨mem_overCube w.2, fun _ => h0⟩
  have hS : ∀ o, IsClosed (S o) := by
    rintro (_ | i)
    exacts [hA.preimage (by fun_prop), isClosed_eq (by fun_prop) continuous_const]
  have hVA {i : Fin j} {w : Z} (hw : w ∈ S none) (hi : w ∈ S (some i)) :
      V (some i) w = V none w := funext (hj.link (s i) (hs i).le w.1 w.2 hw (hface hi))
  have hVV {i k : Fin j} (h : i ≤ k) {w : Z} (hi : w ∈ S (some i)) (hk : w ∈ S (some k)) :
      V (some i) w = V (some k) w :=
    (hK (s k) (hs k)).faceMatrix_eq h (hs k).le w.2 (hface hi) (hface hk)
  have hz : Continuous fun z : Z × I => (z.1.1, z.2) := by fun_prop
  obtain ⟨K', hK'c, hK'S, hK'1, hK'd⟩ := exists_matrixPath_extension_iUnion hS (V := V) (by
    rintro (_ | i)
    · exact hj.continuousOn.comp hz.continuousOn fun z hz => ⟨⟨z.1.2, hz.1⟩, hz.2⟩
    · exact ((hK (s i) (hs i)).continuousOn_faceMatrix (hs i).le).comp hz.continuousOn
        fun z hz => ⟨⟨z.1.2, hface hz.1⟩, hz.2⟩) (by
    rintro (_ | i) (_ | k) w hi hk
    · rfl
    · exact (hVA hi hk).symm
    · exact hVA hk hi
    · exact (le_total i k).elim (fun h => hVV h hi hk) fun h => (hVV h hk hi).symm) (by
    rintro (_ | i) w hw
    · exact hj.apply_one w.1 w.2 hw
    · have hf := X.isFramedMap (s i) j (hs i).le
      exact (congrArg₂ (· * ·) ((hK (s i) (hs i)).apply_one _ (hf.mapsTo w.1 w.2 (hface hw))
        (mem_univ _)) (hf.frame_one w.1 w.2 (hface hw))).trans (one_mul 1)) (by
    rintro (_ | i) w hw t ht
    · exact hj.det_pos w.1 w.2 hw t ht
    · have hf := X.isFramedMap (s i) j (hs i).le
      have h := mul_pos ((hK (s i) (hs i)).det_pos _ (hf.mapsTo w.1 w.2 (hface hw)) (mem_univ _) t
        ht) (hf.det_pos w.1 w.2 (hface hw) t ht)
      rwa [← Matrix.det_mul] at h)
  classical
  let L (w : (P.prod (cube j)).Points (X.unzip j).dim) : I → Matrix (Fin 3) (Fin 3) ℝ :=
    if h : w ∈ Z then K' ⟨w, h⟩ else 0
  have hL {w : (P.prod (cube j)).Points (X.unzip j).dim} (hw : w ∈ Z) : L w = K' ⟨w, hw⟩ :=
    dif_pos hw
  refine ⟨L, ⟨?_, fun w hw _ => ?_, fun w hw _ t ht => ?_, fun w hw _ ho => ?_,
    fun i h w hw _ hi t => ?_⟩, fun w hw hwA => (hL hw).trans (hK'S none _ hwA)⟩
  · rw [Function.update_self, continuousOn_iff_continuous_domRestrict]
    refine (hK'c.comp (f := fun z : (({w ∈ (X.unzip j).space | w.2.1 ∈ (univ : Set P.Point)} ×ˢ
      univ : Set (_ × I))) => ((⟨z.1.1, z.2.1.1⟩ : Z), z.1.2)) (by fun_prop)).congr fun z => ?_
    exact (congrFun (hL z.2.1.1) z.1.2).symm
  · rw [Function.update_self, hL hw]
    exact hK'1 _
  · rw [Function.update_self, hL hw]
    exact hK'd _ t (.inl ht)
  · rw [Function.update_self, hL hw]
    by_cases hwA : w.2.1 ∈ A
    · exact hK'S none ⟨w, hw⟩ hwA ▸ hj.injOn w hw hwA ho
    · have hd := hK'd ⟨w, hw⟩ 0 (.inr (by
        rintro (_ | i) h
        exacts [hwA h, (ho i).1.ne' h]))
      exact (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2
        hd.ne'.isUnit)).comp_injOn (((X.isManifold j).injOn w hw).mono
          (tangentConeAt_mono fun y hy => hy.1))
  · rcases h.lt_or_eq with h | rfl
    · rw [Function.update_self, Function.update_of_ne h.ne, hL hw]
      exact (congrFun (hK'S (some ⟨i, h⟩) ⟨w, hw⟩ (hi.2 h)) t).symm
    · have h := X.refl i w hw
      rw [h.1, h.2, mul_one]
      rfl

/-- **Straightenings extend from a closed set of parameters.** -/
theorem exists_isStraightening (hA : IsClosed A) (hK : ∀ j, X.IsStraighteningAt A K j) :
    ∃ K' : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (X.unzip j).dim → I →
      Matrix (Fin 3) (Fin 3) ℝ, X.IsStraightening K' ∧
        ∀ j, ∀ w ∈ (X.unzip j).space, w.2.1 ∈ A → K' j w = K j w := by
  suffices h : ∀ m ≤ n + 1, ∃ K' : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (X.unzip j).dim →
      I → Matrix (Fin 3) (Fin 3) ℝ,
        (∀ j : Fin (n + 1), (j : ℕ) < m → X.IsStraighteningAt univ K' j) ∧
          ∀ j, ∀ w ∈ (X.unzip j).space, w.2.1 ∈ A → K' j w = K j w by
    obtain ⟨K', hK', hKK'⟩ := h _ le_rfl
    have e (j) (w) (hw : w ∈ (X.unzip j).space) : (X.unzip j).space.indicator (K' j) w = K' j w :=
      indicator_of_mem hw _
    have h (j) := (hK' j j.2).congr (K' := fun j => (X.unzip j).space.indicator (K' j))
      fun i _ w hw _ => e i w hw
    refine ⟨fun j => (X.unzip j).space.indicator (K' j), ⟨fun j w hw => indicator_of_notMem hw _,
      fun j => (h j).continuousOn.mono ?_, fun j w hw => (h j).apply_one w hw (mem_univ _),
      fun j w hw => (h j).det_pos w hw (mem_univ _), fun j w hw => (h j).injOn w hw (mem_univ _),
      fun i j hij w hw => (h j).link i hij w hw (mem_univ _)⟩,
      fun j w hw hA => (e j w hw).trans (hKK' j w hw hA)⟩
    exact prod_mono_left fun w hw => ⟨hw, mem_univ _⟩
  intro m
  induction m with
  | zero => exact fun _ => ⟨K, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨K', hK', hKK'⟩ := ih (Nat.le_of_succ_le hm)
    let j : Fin (n + 1) := ⟨m, hm⟩
    obtain ⟨L, hL, hLK⟩ := ((hK j).congr fun i _ => hKK' i).exists_extension hA fun i hi => hK' i hi
    refine ⟨Function.update K' j L, fun i hi => ?_, fun i w hw hwA => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact (hK' i hi).congr fun k hk w _ _ => by
          rw [Function.update_of_ne (hk.trans_lt (Fin.lt_def.2 hi)).ne]
      · obtain rfl : i = j := Fin.ext hi
        exact hL
    · by_cases hi : i = j
      · subst hi
        rw [Function.update_self, hLK w hw hwA, hKK' _ w hw hwA]
      · rw [Function.update_of_ne hi, hKK' i w hw hwA]

end ConstructibleBundle

end HigherFusion

end
