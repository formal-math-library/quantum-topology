import Canon.Lemmas.HigherFusion.Ribbon.Framings.WallFrames

/-!
# Extension of framings of the walls

A framing of the spaces of frames of a constructible bundle takes the tangent spaces of the walls to
`ℝ³`.  These maps extend to the tangent spaces of the manifolds, linearly and compatibly with the
link maps, and the extension may be prescribed over a closed set of parameters.

## Main definitions

* `HigherFusion.WalledBundle.IsWallExtensionAt φ A E j`: the linear maps `E` extend the framing `φ`
  of the walls over the stratum `j` and the parameters in `A`.

## Main results

* `HigherFusion.WalledBundle.exists_isWallExtensionAt`: such maps extend from a closed set of
  parameters.
-/

open Set Filter Topology
open scoped Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face lower)

/-- Matrices on a closed set extend to a metrizable space, with prescribed values on the ranges of
projections over another closed set. -/
theorem exists_matrix_extension_of_projection {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.MetrizableSpace Z] {C D : Set Z} (hC : IsClosed C) (hD : IsClosed D) {a N : ℕ}
    {V Φ : Z → Matrix (Fin a) (Fin N) ℝ} {q : Z → Matrix (Fin N) (Fin N) ℝ} (hV : ContinuousOn V C)
    (hΦ : ContinuousOn Φ D) (hq : ContinuousOn q D) (hqq : ∀ w ∈ D, q w * q w = q w)
    (hΦq : ∀ w ∈ D, Φ w * q w = Φ w) (h : ∀ w ∈ C, w ∈ D → V w * q w = Φ w) :
    ∃ M : Z → Matrix (Fin a) (Fin N) ℝ, Continuous M ∧ (∀ w ∈ C, M w = V w) ∧
      ∀ w ∈ D, M w * q w = Φ w := by
  classical
  have := TopologicalSpace.metrizableSpaceMetric Z
  have := TietzeExtension.of_tvs ℝ (E := Matrix (Fin a) (Fin N) ℝ)
  obtain ⟨U, hU⟩ := ContinuousMap.exists_restrict_eq hC ⟨C.domRestrict V, hV.domRestrict⟩
  have hU (w) (hw : w ∈ C) : U w = V w := DFunLike.congr_fun hU ⟨w, hw⟩
  have hm {a b c : ℕ} : Continuous fun z : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ =>
    z.1 * z.2 := continuous_fst.matrix_mul continuous_snd
  let R (w : Z) : Matrix (Fin a) (Fin N) ℝ := if w ∈ D then Φ w - U w * q w else 0
  have hRD : ∀ w ∈ D, R w = Φ w - U w * q w := fun w hw => if_pos hw
  have hRC : ∀ w ∈ C, R w = 0 := fun w hw => by
    by_cases hwD : w ∈ D
    · rw [hRD w hwD, hU w hw, h w hw hwD, sub_self]
    · exact if_neg hwD
  have hR : ContinuousOn R (C ∪ D) :=
    (continuousOn_const.congr hRC).union_of_isClosed ((hΦ.sub (hm.comp_continuousOn
      (U.continuous.continuousOn.prodMk hq))).congr hRD) hC hD
  obtain ⟨R', hR'⟩ := ContinuousMap.exists_restrict_eq (hC.union hD)
    ⟨(C ∪ D).domRestrict R, hR.domRestrict⟩
  have hR' (w) (hw : w ∈ C ∪ D) : R' w = R w := DFunLike.congr_fun hR' ⟨w, hw⟩
  refine ⟨fun w => U w + R' w, U.continuous.add R'.continuous, fun w hw => ?_, fun w hw => ?_⟩
  · change U w + R' w = V w
    rw [hR' w (.inl hw), hRC w hw, hU w hw, add_zero]
  · change (U w + R' w) * q w = Φ w
    rw [hR' w (.inr hw), hRD w hw, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc (U w),
      hqq w hw, hΦq w hw, add_sub_cancel]

namespace WalledBundle

variable {P : ParameterSpace} {n : ℕ} {B : WalledBundle P n} {i j k : Fin (n + 1)} {A : Set P.Point}
  {φ : B.frames.Framing 3} {E : ∀ j : Fin (n + 1),
    (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ) → Fin 3 → ℝ}

/-- The derivatives of the link maps are continuous on the tangent vectors. -/
theorem continuousOn_linkDeriv (h : i ≤ j) :
    ContinuousOn (fun x : (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ) =>
      B.linkDeriv i j x.1 x.2) {x ∈ (B.unzip j).tangents | x.1.2.2 ∈ face i j} := by
  rintro ⟨w, v⟩ ⟨⟨hw, hv⟩, hi⟩
  obtain ⟨O, hO, L, hL, hLf⟩ := (B.isLinkMap i j h).toIsSmoothMap.exists_hasFDerivWithinAt hw hi
  have hO' : {x : (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ) |
      x.1 ∈ O} ∈ 𝓝 (w, v) := continuous_fst.continuousAt hO
  rw [← continuousWithinAt_inter hO']
  refine ContinuousOn.congr (f := fun x => L x.1 x.2) ((hL.comp continuousOn_fst
    fun x hx => ⟨⟨hx.1.1.1, hx.1.2⟩, hx.2⟩).clm_apply continuousOn_snd) (fun x hx => ?_) (w, v)
      ⟨⟨⟨hw, hv⟩, hi⟩, mem_of_mem_nhds hO'⟩
  exact (hasFDerivWithinAt_linkDeriv h hx.1.1.1 hx.1.2).unique_on
    (hLf x.1 ⟨⟨hx.1.1.1, hx.1.2⟩, hx.2⟩) hx.1.1.2

/-- The link maps of a stratum to itself are the identities. -/
theorem linkPoint_self {w : (P.prod (cube j)).Points (B.unzip j).dim}
    (hw : w ∈ (B.unzip j).space) : B.linkPoint j j w = w := by
  rw [linkPoint_of_le le_rfl, B.refl j w hw]
  rfl

/-- Their derivatives are the identities. -/
theorem linkDeriv_self {x : (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ)}
    (hx : x ∈ (B.unzip j).tangents) : B.linkDeriv j j x.1 x.2 = x.2 :=
  (hasFDerivWithinAt_linkDeriv le_rfl hx.1 ⟨mem_overCube hx.1, fun h => absurd h (lt_irrefl _)⟩
    ).unique_on ((hasFDerivWithinAt_id _ _).congr (fun y hy => B.refl j (y, x.1.2) hy)
      (B.refl j x.1 hx.1)) hx.2

/-- The image of a frame in terms of the link maps and their derivatives. -/
theorem isImage_iff_linkPoint {m : ℕ} {x : (B.unzip j).TangentFrame m} {y : B.TangentFrame m} :
    B.IsImage x y ↔ y.stratum ≤ j ∧ x.1.1.2.2 ∈ face y.stratum j ∧ y.frame.1 =
      (B.linkPoint y.stratum j x.1.1, (B.linkDeriv y.stratum j x.1.1).comp x.1.2) := by
  refine ⟨fun ⟨h, hf, hp, L, hL, hA⟩ => ⟨h, hf, Prod.ext (hp.trans (linkPoint_of_le h _).symm) ?_⟩,
    fun ⟨h, hf, hy⟩ => ⟨h, hf, (congrArg Prod.fst hy).trans (linkPoint_of_le h _), _,
      hasFDerivWithinAt_linkDeriv h x.2.1 hf, congrArg Prod.snd hy⟩⟩
  exact hA.trans (ContinuousLinearMap.ext fun v =>
    hL.unique_on (hasFDerivWithinAt_linkDeriv h x.2.1 hf) (x.mem_tangents v).2)

/-- The linear maps `E` of the tangent spaces to `ℝ³` extend the framing `φ` of the walls, over the
stratum `j` and the parameters in `A`. -/
structure IsWallExtensionAt (φ : B.frames.Framing 3) (A : Set P.Point) (E : ∀ j : Fin (n + 1),
    (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ) → Fin 3 → ℝ)
    (j : Fin (n + 1)) : Prop where
  continuousOn : ContinuousOn (E j) {x ∈ (B.unzip j).tangents | x.1.2.1 ∈ A}
  exists_matrix : ∀ w, w.2.1 ∈ A → ∃ M : Matrix (Fin 3) (Fin (B.unzip j).dim) ℝ,
    ∀ v, (w, v) ∈ (B.unzip j).tangents → E j (w, v) = M *ᵥ v
  link : ∀ (i : Fin (n + 1)) (h : i ≤ j), ∀ x ∈ (B.unzip j).tangents, x.1.2.1 ∈ A →
    x.1.2.2 ∈ face i j → ∀ L : (Fin (B.unzip j).dim → ℝ) →L[ℝ] (Fin (B.unzip i).dim → ℝ),
      HasFDerivWithinAt (fun y => B.link i j h (y, x.1.2)) L {y | (y, x.1.2) ∈ (B.unzip j).space}
        x.1.1 → E j x = E i ((B.link i j h x.1, x.1.2.1, lower h x.1.2.2), L x.2)
  wall : ∀ (m : ℕ) (x : (B.unzip j).TangentFrame m) (hx : x.1.1.2 ∈ overStratum P j),
    x.1.1 ∈ (B.unzip j).wall → x.1.1.2.1 ∈ A → ∀ u, (φ.map m ⟨j, x, hx⟩).1 u =
      WithLp.toLp 2 (E j (x.1.1, x.1.2 u))

namespace IsWallExtensionAt

/-- Compatibility with the link maps. -/
theorem linkDeriv (hj : IsWallExtensionAt φ A E j) (h : i ≤ j)
    {x : (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ)}
    (hx : x ∈ (B.unzip j).tangents) (hA : x.1.2.1 ∈ A) (hi : x.1.2.2 ∈ face i j) :
    E j x = E i (B.linkPoint i j x.1, B.linkDeriv i j x.1 x.2) := by
  rw [linkPoint_of_le h]
  exact hj.link i h x hx hA hi _ (hasFDerivWithinAt_linkDeriv h hx.1 hi)

/-- On the frames of the walls the linear maps are the framing of their images. -/
theorem map_of_isImage (hE : ∀ i ≤ j, IsWallExtensionAt φ A E i) {m : ℕ}
    {x : (B.unzip j).TangentFrame m} (hx : x.1.1 ∈ (B.unzip j).wall) (hA : x.1.1.2.1 ∈ A)
    {y : B.TangentFrame m} (hy : B.IsImage x y) (u : EuclideanSpace ℝ (Fin m)) :
    (φ.map m y).1 u = WithLp.toLp 2 (E j (x.1.1, x.1.2 u)) := by
  obtain ⟨i, y, hm⟩ := y
  obtain ⟨h, hi, e⟩ := isImage_iff_linkPoint.1 hy
  rw [(hE j le_rfl).linkDeriv h (x.mem_tangents u) hA hi]
  have hw : y.1.1 ∈ (B.unzip i).wall := by
    rw [e, linkPoint_of_le h]
    exact (B.isLinkMap i j h).mapsTo_wall _ hx hi
  refine ((hE i h).wall m y hm hw ?_ u).trans (by rw [e]; rfl)
  rw [e, linkPoint_of_le h]
  exact hA

/-- Linear maps that extend the framing over `A` do so over every part of `A`. -/
theorem mono (h : IsWallExtensionAt φ A E j) {A' : Set P.Point} (hA : A' ⊆ A) :
    IsWallExtensionAt φ A' E j :=
  ⟨h.continuousOn.mono fun _ hx => ⟨hx.1, hA hx.2⟩, fun w hw => h.exists_matrix w (hA hw),
    fun i hij x hx hx' => h.link i hij x hx (hA hx'),
      fun m x hx hw hx' => h.wall m x hx hw (hA hx')⟩

/-- Only the values at the tangent vectors of the lower unzips over `A` matter. -/
theorem congr (h : IsWallExtensionAt φ A E j) {E' : ∀ j : Fin (n + 1),
    (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ) → Fin 3 → ℝ}
    (e : ∀ i ≤ j, ∀ x ∈ (B.unzip i).tangents, x.1.2.1 ∈ A → E' i x = E i x) :
    IsWallExtensionAt φ A E' j where
  continuousOn := h.continuousOn.congr fun x hx => e j le_rfl x hx.1 hx.2
  exists_matrix w hw := (h.exists_matrix w hw).imp fun M hM v hv =>
    (e j le_rfl _ hv hw).trans (hM v hv)
  link i hij x hx hA hi L hL := by
    have hm := linkDeriv_mem hij hx.1 hi hx.2
    rw [linkPoint_of_le hij, (hasFDerivWithinAt_linkDeriv hij hx.1 hi).unique_on hL hx.2] at hm
    rw [e j le_rfl x hx hA, e i hij _ ⟨(B.isLinkMap i j hij).mapsTo x.1 hx.1 hi, hm⟩ hA]
    exact h.link i hij x hx hA hi L hL
  wall m x hx hw hA u := by
    rw [e j le_rfl _ (x.mem_tangents u) hA, h.wall m x hx hw hA u]

/-- The maps that those over a lower stratum prescribe on the face towards it. -/
theorem continuousOn_face (hi : IsWallExtensionAt φ univ E i) (h : i ≤ j) :
    ContinuousOn (fun x : (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ) =>
      E i (B.linkPoint i j x.1, B.linkDeriv i j x.1 x.2))
      {x ∈ (B.unzip j).tangents | x.1.2.2 ∈ face i j} :=
  hi.continuousOn.comp (((continuousOn_linkPoint h).comp continuousOn_fst
    fun _ hx => ⟨hx.1.1, hx.2⟩).prodMk (continuousOn_linkDeriv h)) fun _ hx =>
      ⟨⟨linkPoint_mem h hx.1.1 hx.2, linkDeriv_mem h hx.1.1 hx.2 hx.1.2⟩, mem_univ _⟩

/-- The maps prescribed by two lower strata agree. -/
theorem face_eq (hj : IsWallExtensionAt φ univ E j) (h : i ≤ j) (h' : j ≤ k)
    {x : (P.prod (cube k)).Points (B.unzip k).dim × (Fin (B.unzip k).dim → ℝ)}
    (hx : x ∈ (B.unzip k).tangents) (hi : x.1.2.2 ∈ face i k) (hk : x.1.2.2 ∈ face j k) :
    E i (B.linkPoint i k x.1, B.linkDeriv i k x.1 x.2) =
      E j (B.linkPoint j k x.1, B.linkDeriv j k x.1 x.2) := by
  have hf : (B.linkPoint j k x.1).2.2 ∈ face i j := by
    rw [linkPoint_of_le h']
    exact Region.lower_mem_face h' hi
  rw [hj.linkDeriv h ⟨linkPoint_mem h' hx.1 hk, linkDeriv_mem h' hx.1 hk hx.2⟩ (mem_univ _) hf,
    linkPoint_linkPoint h h' hx.1 hi hk]
  exact congrArg (fun v => E i (B.linkPoint i k x.1, v)) ((hasFDerivWithinAt_linkDeriv (h.trans h')
    hx.1 hi).unique_on (hasFDerivWithinAt_comp_linkDeriv h h' hx.1 hi hk) hx.2)

/-- Maps over a closed set of parameters and over the lower strata extend to all of the stratum. -/
theorem exists_extension (hA : IsClosed A) (hj : IsWallExtensionAt φ A E j)
    (hE : ∀ i < j, IsWallExtensionAt φ univ E i) :
    ∃ E' : (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ) → Fin 3 → ℝ,
      IsWallExtensionAt φ univ (Function.update E j E') j ∧
        ∀ x ∈ (B.unzip j).tangents, x.1.2.1 ∈ A → E' x = E j x := by
  classical
  have hW := B.isManifold j
  have : TopologicalSpace.MetrizableSpace (P.prod (cube j)).Point :=
    (Function.LeftInverse.isEmbedding (P.prod (cube j)).retract_vec
      (P.prod (cube j)).continuous_retract (P.prod (cube j)).continuous_vec).metrizableSpace
  obtain ⟨p, hp, hpT⟩ := hW.exists_projection
  obtain ⟨q, Φ, hq, hΦ, hqΦ⟩ := exists_wallFraming φ j
  let s (i : Fin j) : Fin (n + 1) := ⟨i, i.2.trans j.2⟩
  have hs (i : Fin j) : s i < j := i.2
  -- the closed sets where the maps are given, and these maps
  let S : Option (Fin j) → Set ((P.prod (cube j)).Points (B.unzip j).dim) := fun o =>
    o.elim {w | w.2.1 ∈ A} fun i => {w | w.2.2 i = 0}
  let ε (o : Option (Fin j)) :
      (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ) → Fin 3 → ℝ :=
    o.elim (E j) fun i x => E (s i) (B.linkPoint (s i) j x.1, B.linkDeriv (s i) j x.1 x.2)
  have hface {i : Fin j} {w : (P.prod (cube j)).Points (B.unzip j).dim}
      (hw : w ∈ (B.unzip j).space) (h0 : w ∈ S (some i)) : w.2.2 ∈ face (s i) j :=
    ⟨mem_overCube hw, fun _ => h0⟩
  have hS : ∀ o, IsClosed (S o) := by
    rintro (_ | i)
    exacts [hA.preimage (by fun_prop), isClosed_eq (by fun_prop) continuous_const]
  have hεc (o) : ContinuousOn (ε o) {x ∈ (B.unzip j).tangents | x.1 ∈ S o} := by
    obtain (_ | i) := o
    · exact hj.continuousOn
    · exact ((hE (s i) (hs i)).continuousOn_face (hs i).le).mono
        fun x hx => ⟨hx.1, hface hx.1.1 hx.2⟩
  have hεm (o w) (hw : w ∈ S o) : ∃ M : Matrix (Fin 3) (Fin (B.unzip j).dim) ℝ,
      ∀ v, (w, v) ∈ (B.unzip j).tangents → ε o (w, v) = M *ᵥ v := by
    obtain (_ | i) := o
    · exact hj.exists_matrix w hw
    · obtain ⟨M, hM⟩ := (hE (s i) (hs i)).exists_matrix (B.linkPoint (s i) j w) (mem_univ _)
      refine ⟨M * LinearMap.toMatrix' (B.linkDeriv (s i) j w).toLinearMap, fun v hv => ?_⟩
      rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
      exact hM _ ⟨linkPoint_mem (hs i).le hv.1 (hface hv.1 hw),
        linkDeriv_mem (hs i).le hv.1 (hface hv.1 hw) hv.2⟩
  have hεε (o o' x) (hx : x ∈ (B.unzip j).tangents) (ho : x.1 ∈ S o) (ho' : x.1 ∈ S o') :
      ε o x = ε o' x := by
    have h1 (i) (hi : x.1 ∈ S (some i)) (hA : x.1 ∈ S none) : ε none x = ε (some i) x :=
      hj.linkDeriv (hs i).le hx hA (hface hx.1 hi)
    have h2 {i i' : Fin j} (h : i ≤ i') (hi : x.1 ∈ S (some i)) (hi' : x.1 ∈ S (some i')) :
        ε (some i) x = ε (some i') x :=
      (hE (s i') (hs i')).face_eq (i := s i) h (hs i').le hx (hface hx.1 hi) (hface hx.1 hi')
    obtain (_ | i) := o <;> obtain (_ | i') := o'
    · rfl
    · exact h1 i' ho' ho
    · exact (h1 i ho ho').symm
    · exact (le_total i i').elim (fun h => h2 h ho ho') fun h => (h2 h ho' ho).symm
  have hεw (o m) (x : (B.unzip j).TangentFrame m) (y) (hx : x.1.1 ∈ (B.unzip j).wall)
      (ho : x.1.1 ∈ S o) (hy : B.IsImage x y) (u) :
      (φ.map m y).1 u = WithLp.toLp 2 (ε o (x.1.1, x.1.2 u)) := by
    obtain (_ | i) := o
    · exact map_of_isImage (fun i hi => hi.lt_or_eq.elim (fun h => (hE i h).mono (subset_univ A))
        fun h => h ▸ hj) hx ho hy u
    · have hi := hface x.2.1 ho
      have hL := (B.isLinkMap (s i) j (hs i).le).injOn_wall hW (B.isManifold (s i)) hx hi
        (hasFDerivWithinAt_linkDeriv (hs i).le x.2.1 hi)
      let x' : (B.unzip (s i)).TangentFrame m := ⟨(B.linkPoint (s i) j x.1.1,
        (B.linkDeriv (s i) j x.1.1).comp x.1.2), linkPoint_mem (hs i).le x.2.1 hi,
          fun v v' e => x.2.2.1 (hL.2 (x.2.2.2 v) (x.2.2.2 v') e), fun v => by
            rw [linkPoint_of_le (hs i).le]
            exact hL.1 (x.2.2.2 v)⟩
      have hx' : x'.1.1 ∈ (B.unzip (s i)).wall := by
        change B.linkPoint (s i) j x.1.1 ∈ _
        rw [linkPoint_of_le (hs i).le]
        exact (B.isLinkMap (s i) j (hs i).le).mapsTo_wall _ hx hi
      obtain ⟨y', hy'⟩ := exists_isImage_of_mem_wall x' hx'
      rw [hy.unique (hy'.of_linkPoint (hs i).le hi rfl)]
      exact map_of_isImage (fun k hk => hE k (hk.trans_lt (hs i))) hx' (mem_univ _) hy' u
  have hpt {w} (hw : w ∈ (B.unzip j).space) (u) : (w, p w *ᵥ u) ∈ (B.unzip j).tangents :=
    ⟨hw, (hpT w hw).2.2 u⟩
  -- their matrices
  let V (o : Option (Fin j)) (w : (P.prod (cube j)).Points (B.unzip j).dim) :
      Matrix (Fin 3) (Fin (B.unzip j).dim) ℝ := .of fun a k => ε o (w, p w *ᵥ Pi.single k 1) a
  have hV (o) {w} (hw : w ∈ (B.unzip j).space) (ho : w ∈ S o) (u) :
      V o w *ᵥ u = ε o (w, p w *ᵥ u) := by
    obtain ⟨M, hM⟩ := hεm o w ho
    have e : V o w = M * p w := by
      ext a k
      refine (congrFun (hM _ (hpt hw _)) a).trans ?_
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
      rfl
    rw [e, ← Matrix.mulVec_mulVec, hM _ (hpt hw _)]
  have hVc (o) : ContinuousOn (V o) ((B.unzip j).space ∩ S o) := by
    refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun k =>
      (continuous_apply a).comp_continuousOn ((hεc o).comp (continuousOn_id.prodMk ?_)
        fun w hw => ⟨hpt hw.1 _, hw.2⟩)
    exact (continuous_id.matrix_mulVec continuous_const).comp_continuousOn
      (hp.mono inter_subset_left)
  let Z := (B.unzip j).space
  let V₀ (w : Z) : Matrix (Fin 3) (Fin (B.unzip j).dim) ℝ :=
    if h : ∃ o, w.1 ∈ S o then V h.choose w else 0
  have hV₀ (o) (w : Z) (ho : w.1 ∈ S o) : V₀ w = V o w := by
    have h : ∃ o, w.1 ∈ S o := ⟨o, ho⟩
    refine (dif_pos h).trans (Matrix.ext fun a k => ?_)
    exact congrFun (hεε _ _ _ (hpt w.2 _) h.choose_spec ho) a
  have hV₀c : ContinuousOn V₀ (⋃ o, {w : Z | w.1 ∈ S o}) := by
    refine (locallyFinite_of_finite _).continuousOn_iUnion
      (fun o => (hS o).preimage continuous_subtype_val) fun o => ?_
    exact ((hVc o).comp continuous_subtype_val.continuousOn fun w hw => ⟨w.2, hw⟩).congr
      fun w hw => hV₀ o w hw
  have hqT (w) (hw : w ∈ (B.unzip j).wall) (u) : q w *ᵥ (q w *ᵥ u) = q w *ᵥ u :=
    (hqΦ w hw).1.2.1 _ ((hqΦ w hw).1.2.2 u)
  obtain ⟨M, hM, hMV, hMq⟩ := exists_matrix_extension_of_projection (Z := Z)
    (isClosed_iUnion_of_finite fun o => (hS o).preimage continuous_subtype_val)
    (hW.isClosed_wall (isClosed_overCube P j)) (Φ := fun w => Φ w) (q := fun w => q w) hV₀c
    (hΦ.comp continuous_subtype_val.continuousOn fun w hw => hw)
    (hq.comp continuous_subtype_val.continuousOn fun w hw => hw) (fun w hw =>
      Matrix.toLin'.injective (LinearMap.ext fun u => by simpa using hqT w hw u))
    (fun w hw => (hqΦ w hw).2.1) (fun w hw hw' => by
      obtain ⟨o, ho⟩ := mem_iUnion.1 hw
      refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
      simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
      have ht := (hqΦ w hw').1.2.2 u
      obtain ⟨m, x, hx, hxt⟩ := hW.exists_tangentFrame w.2
      obtain ⟨v, hv⟩ := hxt _ ht
      obtain ⟨y, hy⟩ := exists_isImage_of_mem_wall x (hx ▸ hw')
      have h1 := hεw o m x y (hx ▸ hw') (hx ▸ ho) hy v
      rw [(hqΦ w hw').2.2 m x y hx hy v, hx, hv, Matrix.mulVec_mulVec, (hqΦ w hw').2.1] at h1
      have h2 := (hpT w w.2).2.1 _ (tangentConeAt_mono (fun _ h => h.1) ht)
      rw [hV₀ o w ho, hV o w.2 ho, h2]
      exact (WithLp.toLp_injective 2 h1).symm)
  classical
  let E' (x : (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ)) : Fin 3 → ℝ :=
    if h : x.1 ∈ Z then M ⟨x.1, h⟩ *ᵥ x.2 else 0
  have hE' (x) (hx : x.1 ∈ Z) : E' x = M ⟨x.1, hx⟩ *ᵥ x.2 := dif_pos hx
  have hE'ε (o x) (hx : x ∈ (B.unzip j).tangents) (ho : x.1 ∈ S o) : E' x = ε o x := by
    rw [hE' x hx.1, hMV ⟨x.1, hx.1⟩ (mem_iUnion.2 ⟨o, ho⟩), hV₀ o _ ho, hV o hx.1 ho,
      (hpT x.1 hx.1).2.1 _ hx.2]
  refine ⟨E', ⟨?_, fun w _ => ?_, fun i h x hx _ hi L hL => ?_, fun m x hy hx _ u => ?_⟩,
    fun x hx hA => hE'ε none x hx hA⟩
  · rw [Function.update_self, continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun x : {x ∈ (B.unzip j).tangents | x.1.2.1 ∈ (univ : Set P.Point)} =>
        M ⟨x.1.1, x.2.1.1⟩ *ᵥ x.1.2 :=
      (hM.comp (f := fun x : {x ∈ (B.unzip j).tangents | x.1.2.1 ∈ (univ : Set P.Point)} =>
        (⟨x.1.1, x.2.1.1⟩ : Z)) (by fun_prop)).matrix_mulVec (by fun_prop)
    exact hc.congr fun x => (hE' x.1 x.2.1.1).symm
  · by_cases hw : w ∈ Z
    · exact ⟨M ⟨w, hw⟩, fun v _ => by rw [Function.update_self]; exact hE' (w, v) hw⟩
    · exact ⟨0, fun v hv => absurd hv.1 hw⟩
  · rw [← linkPoint_of_le, ← (hasFDerivWithinAt_linkDeriv h hx.1 hi).unique_on hL hx.2]
    rcases h.lt_or_eq with h | rfl
    · rw [Function.update_self, Function.update_of_ne h.ne]
      exact hE'ε (some ⟨i, h⟩) x hx (hi.2 h)
    · rw [linkPoint_self hx.1, linkDeriv_self hx]
  · rw [Function.update_self, (hqΦ _ hx).2.2 m x _ rfl (isImage_self ⟨j, x, hy⟩) u, hE' _ x.2.1]
    rw [← hMq ⟨x.1.1, x.2.1⟩ hx, ← Matrix.mulVec_mulVec, (hqΦ _ hx).1.2.1 _ (x.2.2.2 u)]

end IsWallExtensionAt

/-- **Linear maps that extend a framing of the walls** extend from a closed set of parameters. -/
theorem exists_isWallExtensionAt (hA : IsClosed A) (hE : ∀ j, IsWallExtensionAt φ A E j) :
    ∃ E' : ∀ j : Fin (n + 1),
        (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ) → Fin 3 → ℝ,
      (∀ j, IsWallExtensionAt φ univ E' j) ∧
        ∀ j, ∀ x ∈ (B.unzip j).tangents, x.1.2.1 ∈ A → E' j x = E j x := by
  suffices h : ∀ m ≤ n + 1, ∃ E' : ∀ j : Fin (n + 1),
      (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ) → Fin 3 → ℝ,
        (∀ j : Fin (n + 1), (j : ℕ) < m → IsWallExtensionAt φ univ E' j) ∧
          ∀ j, ∀ x ∈ (B.unzip j).tangents, x.1.2.1 ∈ A → E' j x = E j x from
    (h _ le_rfl).imp fun _ h => ⟨fun j => h.1 j j.2, h.2⟩
  intro m
  induction m with
  | zero => exact fun _ => ⟨E, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨E', hE', hEE'⟩ := ih (Nat.le_of_succ_le hm)
    let j : Fin (n + 1) := ⟨m, hm⟩
    obtain ⟨L, hL, hLE⟩ := ((hE j).congr fun i _ => hEE' i).exists_extension hA fun i hi => hE' i hi
    refine ⟨Function.update E' j L, fun i hi => ?_, fun i x hx hxA => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact (hE' i hi).congr fun k hk x _ _ => by
          rw [Function.update_of_ne (hk.trans_lt (Fin.lt_def.2 hi)).ne]
      · obtain rfl : i = j := Fin.ext hi
        exact hL
    · by_cases hi : i = j
      · subst hi
        rw [Function.update_self, hLE x hx hxA, hEE' _ x hx hxA]
      · rw [Function.update_of_ne hi, hEE' i x hx hxA]

end WalledBundle

end HigherFusion

end
