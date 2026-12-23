/-
Bordisms which are parts of four-manifolds with a Hopf map.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphSymm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.TimedEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfOrientation
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Positive
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Unique

/-!
# Parts of four-manifolds with a Hopf map

A four-manifold with a Hopf map has a bundle over the orbifold of this map.  If the manifold is a
cylinder far out, over a three-manifold which consists of slices, and if the Hopf map does not
depend on the time there, then it is a bordism between the slices.  The identifications of the
fibres with the quaternions tell how the bundles of the slices are glued to that of the manifold.
If there is a neck as well, then the bordism is a composite.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfOver F o ψ U`: the bundle of a Hopf map over an
  oriented manifold.
* `FurtherProofs.Orbifold.FloerSlice.IsHopf N o ψ a m`: slices in a three-manifold with a Hopf
  map.
* `FurtherProofs.Orbifold.IsHopfDivision N o ψ a m`: three-manifolds which consist of slices.
* `FurtherProofs.Orbifold.Bordism.IsHopfPart X F U V e e' m m'`: the bordism of a part.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsHopfPart.exists_isIsomorphism`: uniqueness.
* `FurtherProofs.Orbifold.Bordism.IsHopfPart.image`: other four-manifolds with the same part.
* `FurtherProofs.Orbifold.exists_isHopfPart`: composites.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join (IsCut earlyEnd lateEnd)
open Manifold3 (realLine)

section Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n}

/-- The bundle `F` over an oriented manifold is that of the Hopf map `ψ`, by the maps `U`. -/
structure QuaternionBundle.IsHopfOver (F : QuaternionBundle T) (o : Manifold.Orientation I M)
    (ψ : M → ℂ × ℂ) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop extends F.IsHopfBy ψ U where
  isHopfMap : IsHopfMap I ψ
  isHopfSpace : IsHopfSpace I ψ
  isOver : T.IsOver o

end Bundle

section Slice

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The slice `N` is a part of the oriented three-manifold `Y`, by the map `a`, and its bundle is
that of the Hopf map `ψ`, by the maps `m`. -/
def FloerSlice.IsHopf (N : FloerSlice) (o : Manifold.Orientation (𝓡 3) Y) (ψ : Y → ℂ × ℂ)
    (a : N.Space → Y) (m : N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop :=
  ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N.Space) (_ : IsManifold (𝓡 3) ∞ N.Space)
    (o' : Manifold.Orientation (𝓡 3) N.Space), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ a ∧
      o'.Preserves o a ∧ N.bundle.IsHopfOver o' (fun x => ψ (a x)) m

/-- The oriented three-manifold `Y` with the Hopf map `ψ` consists of the slices `N`. -/
structure IsHopfDivision {ι : Type} (N : ι → FloerSlice) (o : Manifold.Orientation (𝓡 3) Y)
    (ψ : Y → ℂ × ℂ) (a : ∀ i, (N i).Space → Y) (m : ∀ i, (N i).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :
    Prop where
  isHopf (i : ι) : (N i).IsHopf o ψ (a i) (m i)
  bijective : Bijective fun p : Σ i, (N i).Space => a p.1 p.2

end Slice

/-- The identifications of fibres which belong to the maps `m` on a slice and `U` on a
four-manifold. -/
def hopfMark {N : FloerSlice} {M : Type*} (m : N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (e : ℝ × N.Space → M) (p : ℝ × N.Space) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  (m p.2).symm.trans (U (e p))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}

section Mark

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {N : FloerSlice} {o : Manifold.Orientation (𝓡 3) Y} {ψ : Y → ℂ × ℂ}
  {a : N.Space → Y} {m : N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- The three-manifold may be replaced by another one which contains it. -/
theorem FloerSlice.IsHopf.comp (h : N.IsHopf o ψ a m) {Y' : Type} [TopologicalSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o' : Manifold.Orientation (𝓡 3) Y'} {ψ' : Y' → ℂ × ℂ} {j : Y → Y'}
    (hj : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j) (ho : o.Preserves o' j) (hψ : ∀ y, ψ' (j y) = ψ y) :
    N.IsHopf o' ψ' (fun x => j (a x)) m := by
  obtain ⟨i₁, i₂, oN, ha, hoN, hF⟩ := h
  have h1 : N.bundle.IsHopfOver oN (fun x => ψ' (j (a x))) m := by simpa only [hψ] using hF
  exact ⟨i₁, i₂, oN, fun x => (ha x).comp _ _ (hj (a x)), ho.comp hoN
    (hj.mdifferentiable (by simp)) (ha.mdifferentiable (by simp)), h1⟩

/-- Isomorphisms of the fibres which belong to two identifications with the quaternions. -/
private theorem map_mul_symm_trans {m m' : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hm : ∀ p q, m (p * q) = m p * m q) (hm' : ∀ p q, m' (p * q) = m' p * m' q) (p q : ℍ[ℝ]) :
    m.symm.trans m' (p * q) = m.symm.trans m' p * m.symm.trans m' q := by
  have h1 : m.symm (p * q) = m.symm p * m.symm q := m.injective (by simp [hm])
  rw [LinearIsometryEquiv.trans_apply, h1, hm']
  rfl

/-- **Pieces of the cylinder** over a slice in a four-manifold with a Hopf map. -/
theorem FloerSlice.IsHopf.isMark (h : N.IsHopf o ψ a m) {F : QuaternionBundle T}
    {oM : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) M} {ψM : M → ℂ × ℂ}
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hF : F.IsHopfOver oM ψM U)
    {c : OpenPartialHomeomorph (ℝ × N.Space) M} {c₀ : ℝ × Y → M}
    (hc : ∀ p ∈ c.source, c p = c₀ (p.1, a p.2)) (hs : ∀ p ∈ c.source,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ c₀ (p.1, a p.2))
    (ho : ∀ p ∈ c.source, (realLine.prod o).PreservesAt oM c₀ (p.1, a p.2))
    (hψ : ∀ p ∈ c.source, ψM (c p) = ψ (a p.2)) : IsMark F N c (hopfMark m U c) := by
  obtain ⟨_, _, oN, ha, hoN, hN⟩ := h
  have h1 (p : ℝ × N.Space) : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map id a) p := IsLocalDiffeomorphAt.prodMap
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1) (ha p.2)
  have h2 {p : ℝ × N.Space} (hp : p ∈ c.source) : c₀ ∘ Prod.map id a =ᶠ[𝓝 p] c :=
    (c.open_source.eventually_mem hp).mono fun q hq => (hc q hq).symm
  have h3 (p : ℝ × N.Space) (hp : p ∈ c.source) :
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ c p :=
    isLocalDiffeomorphAt_congr_of_eventuallyEq ((h1 p).comp _ _ (hs p hp)) (h2 hp)
  have h4 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ c c.source := fun p hp =>
    (h3 p hp).contMDiffAt.contMDiffWithinAt
  have h5 := contMDiffOn_symm_of_isLocalDiffeomorphAt h3
  have h6 (p : ℝ × N.Space) (hp : p ∈ c.source) : (realLine.prod oN).PreservesAt oM c p :=
    (Orientation.PreservesAt.comp (f := Prod.map id a) (ho p hp)
      (Orientation.PreservesAt.prodMap (Orientation.preservesAt_id _ _) (hoN p.2)
        mdifferentiableAt_id ((ha p.2).mdifferentiableAt (by simp)))
      ((hs p hp).mdifferentiableAt (by simp))
        ((h1 p).mdifferentiableAt (by simp))).congr_of_eventuallyEq (h2 hp)
  exact ⟨hN.isOver.cylinder.isPositive hF.isHopfMap hF.isHopfSpace hN.isHopfSpace.cylinder
    hF.isOver h4 h5 hψ h6, fun p => map_mul_symm_trans (hN.map_mul p.2) (hF.map_mul (c p)),
    hN.toIsHopfBy.cylinder.isCovered hF.isHopfMap hF.isHopfSpace hN.isHopfSpace.cylinder
      hF.toIsHopfBy h4 h5 hψ⟩

end Mark

/-- The bordism `X` is the part `V` of a four-manifold with the bundle of a Hopf map.  From the time
one on its ends are `e` and `e'`. -/
def Bordism.IsHopfPart {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} (X : Bordism N N')
    (F : QuaternionBundle T) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (V : Set M)
    (e : ∀ i, ℝ × (N i).Space → M) (e' : ∀ k, ℝ × (N' k).Space → M)
    (m : ∀ i, (N i).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (m' : ∀ k, (N' k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop :=
  ∃ a R, X.IsPart F V e e' (fun i => hopfMark (m i) U (e i)) (fun k => hopfMark (m' k) U (e' k)) a R

section Part

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {X X' : Bordism N N'}
  {F : QuaternionBundle T} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {V : Set M} {e : ∀ i, ℝ × (N i).Space → M}
  {e' : ∀ k, ℝ × (N' k).Space → M} {m : ∀ i, (N i).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {m' : ∀ k, (N' k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

omit [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] in
/-- **Uniqueness.** -/
theorem Bordism.IsHopfPart.exists_isIsomorphism (h : X.IsHopfPart F U V e e' m m')
    (h' : X'.IsHopfPart F U V e e' m m') : ∃ j S, X.IsIsomorphism X' j S :=
  let ⟨_, _, h⟩ := h
  let ⟨_, _, h'⟩ := h'
  ⟨_, h.isIsomorphism h'⟩

omit [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] in
/-- The ends may be numbered in another way. -/
theorem Bordism.IsHopfPart.reindex (h : X.IsHopfPart F U V e e' m m') {ι' κ' : Type} (f : ι' ≃ ι)
    (f' : κ' ≃ κ) : (X.reindex f f').IsHopfPart F U V (fun i => e (f i)) (fun k => e' (f' k))
      (fun i => m (f i)) fun k => m' (f' k) :=
  let ⟨_, _, h⟩ := h
  ⟨_, _, h.reindex f f'⟩

/-- **The four-manifold may be replaced** by another one which contains the part. -/
theorem Bordism.IsHopfPart.image (h : X.IsHopfPart F U V e e' m m')
    {o : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) M} {ψ : M → ℂ × ℂ} (hF : F.IsHopfOver o ψ U)
    {M' : Type} [TopologicalSpace M'] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M']
    [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M'] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M']
    {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M' 4} {F' : QuaternionBundle T'}
    {o' : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) M'} {ψ' : M' → ℂ × ℂ}
    {U' : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hF' : F'.IsHopfOver o' ψ' U') {b : OpenPartialHomeomorph M M'}
    (hb : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ b b.source)
    (hb' : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ b.symm b.target)
    (ho : ∀ x ∈ b.source, o.PreservesAt o' b x) (hV : V ⊆ b.source) (hψ : ∀ x ∈ V, ψ' (b x) = ψ x) :
    X.IsHopfPart F' U' (b '' V) (fun i p => b (e i p)) (fun k p => b (e' k p)) m m' := by
  obtain ⟨a, R, h⟩ := h
  have hVo : IsOpen V := h.target_eq ▸ a.open_target
  have h1 : (b.restrOpen V hVo).source ⊆ b.source := inter_subset_left
  have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (b.restrOpen V hVo)
    (b.restrOpen V hVo).source := hb.mono h1
  have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (b.restrOpen V hVo).symm
    (b.restrOpen V hVo).target := hb'.mono inter_subset_left
  have h4 : ∀ x ∈ (b.restrOpen V hVo).source, ψ' (b.restrOpen V hVo x) = ψ x := fun x hx =>
    hψ x hx.2
  have h5 (m : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (x : M) :
      (m.symm.trans (U x)).trans ((U x).symm.trans (U' (b x))) = m.symm.trans (U' (b x)) :=
    LinearIsometryEquiv.ext fun p => congrArg (U' (b x)) ((U x).symm_apply_apply _)
  have h6 := h.trans (hF.isOver.isPositive hF'.isHopfMap hF'.isHopfSpace hF.isHopfSpace hF'.isOver
    h2 h3 h4 fun x hx => ho x hx.1) (fun x => map_mul_symm_trans (hF.map_mul x) (hF'.map_mul (b x)))
      (hF.toIsHopfBy.isCovered hF'.isHopfMap hF'.isHopfSpace hF.isHopfSpace hF'.toIsHopfBy h2 h3 h4)
        fun x hx => ⟨hV hx, hx⟩
  simp only [hopfMark, h5] at h6
  exact ⟨_, _, h6⟩

end Part

section Composite

open InstantonKnot (IsTimed)

variable {Y Z : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {F : QuaternionBundle T}
  {oM : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) M} {ψM : M → ℂ × ℂ}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {o : Manifold.Orientation (𝓡 3) Y}
  {oZ : Manifold.Orientation (𝓡 3) Z} {ψ : Y → ℂ × ℂ} {ψZ : Z → ℂ × ℂ}
  {i : OpenPartialHomeomorph (ℝ × Y) M} {t : M → ℝ} {b : ℝ}
  {ι₁ ι₂ κ₁ κ₂ : Type} {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice} {N₁' : κ₁ → FloerSlice}
  {N₂' : κ₂ → FloerSlice} {K : FloerSlice} {a₁ : ∀ i, (N₁ i).Space → Y}
  {a₂ : ∀ i, (N₂ i).Space → Y} {a₁' : ∀ k, (N₁' k).Space → Y} {a₂' : ∀ k, (N₂' k).Space → Y}
  {k : K.Space → Z} {m₁ : ∀ i, (N₁ i).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {m₂ : ∀ i, (N₂ i).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {m₁' : ∀ k, (N₁' k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {m₂' : ∀ k, (N₂' k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {n : K.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- The ends of a four-manifold with a Hopf map and a proper time, at positive times or at negative
ones. -/
private theorem IsHopfDivision.exists_isMark [T2Space M] (hF : F.IsHopfOver oM ψM U)
    (ht : IsTimed o oM i t b) (hψ : ∀ p, b < |p.1| → ψM (i p) = ψ p.2) {ε : ℝ} (hε : ε * ε = 1)
    {ι : Type} {N : ι → FloerSlice} {a : ∀ j, (N j).Space → Y}
    {m : ∀ j, (N j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (ha : IsHopfDivision N o ψ a m) :
    ∃ e : ∀ j, OpenPartialHomeomorph (ℝ × (N j).Space) M,
      (∀ j p, e j p = i (p.1 + ε * b, a j p.2)) ∧
        (∀ j, (e j).source = {p | 0 < ε * p.1} ∧ IsMark F (N j) (e j) (hopfMark (m j) U (e j)) ∧
          IsClosed (e j '' {p | 1 ≤ ε * p.1})) ∧
        Pairwise (onFun Disjoint fun j => (e j).target) ∧
        ∀ r, 0 ≤ r → ⋃ j, e j '' {p | r < ε * p.1} = {z | b + r < ε * t z} := by
  have : SigmaCompactSpace M := ⟨⟨fun n : ℕ => t ⁻¹' Icc (-n) n, fun n => ht.isCompact_time _ _,
    eq_univ_of_forall fun z => mem_iUnion.2 ((exists_nat_ge |t z|).imp fun n hn => abs_le.1 hn)⟩⟩
  obtain ⟨T₀, hT₀⟩ := InstantonKnot.MetricFrame.exists_isOriented (n := 4) oM (by simp)
    (by norm_num)
  choose h1 h2 oN h3 h4 h5 using ha.isHopf
  choose T' hT' using fun j => InstantonKnot.MetricFrame.exists_isOriented (n := 3) (oN j) (by simp)
    (by norm_num)
  obtain ⟨e, he, hs, hd, hU⟩ := ht.exists_ends hε 0 hT' h3 h4 ha.bijective hT₀
  simp only [add_zero, neg_zero] at he hs hU
  refine ⟨e, he, fun j => ⟨(hs j).1, ?_, (hs j).2.2 1 one_pos⟩, hd, hU⟩
  have hb (p : ℝ × (N j).Space) (hp : p ∈ (e j).source) : b < |p.1 + ε * b| := by
    have hp : 0 < ε * p.1 := (hs j).1.le hp
    have h6 : ε * (p.1 + ε * b) = ε * p.1 + b := by rw [mul_add, ← mul_assoc, hε, one_mul]
    have h7 : |ε| = 1 := by rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp
    rw [← one_mul |_|, ← h7, ← abs_mul, h6]
    exact (by linarith : b < ε * p.1 + b).trans_le (le_abs_self _)
  have h6 (p : ℝ × (N j).Space) (hp : p ∈ (e j).source) :
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ i (p.1 + ε * b, a j p.2) :=
    PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ { i with
      contMDiffOn_toFun := ht.contMDiffOn
      contMDiffOn_invFun := ht.contMDiffOn_symm } (ht.mem_source _ (hb p hp))
  have h7 (r : ℝ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r : ℝ => r + ε * b) r :=
    PartialDiffeomorph.isLocalDiffeomorphAt _ _ _
      { (Homeomorph.addRight (ε * b)).toOpenPartialHomeomorph with
        contMDiffOn_toFun := (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
        contMDiffOn_invFun := (contDiff_id.add contDiff_const).contMDiff.contMDiffOn } (mem_univ r)
  have h8 (q : ℝ × Y) : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map (fun r : ℝ => r + ε * b) id) q :=
    (h7 q.1).prodMap ((Diffeomorph.refl (𝓡 3) Y ∞).isLocalDiffeomorph q.2)
  refine (ha.isHopf j).isMark hF (c₀ := i ∘ Prod.map (fun r : ℝ => r + ε * b) id)
    (fun p _ => he j p) (fun p hp => (h8 _).comp _ _ (h6 p hp)) (fun p hp => ?_) fun p hp => ?_
  · exact Orientation.PreservesAt.comp (ht.preservesAt _ (ht.mem_source _ (hb p hp)))
      (Orientation.PreservesAt.prodMap (Orientation.preservesAt_ofModel_of_hasDerivAt_pos
        ((hasDerivAt_id p.1).add_const (ε * b)) one_pos _) (Orientation.preservesAt_id _ _)
        ((h7 _).mdifferentiableAt (by simp)) mdifferentiableAt_id)
      ((h6 p hp).mdifferentiableAt (by simp)) ((h8 _).mdifferentiableAt (by simp))
  · rw [he]
    exact hψ _ (hb p hp)

/-- **The ends** of a four-manifold with a Hopf map and a proper time. -/
private theorem IsHopfDivision.exists_isMarkedSpace [T2Space M]
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hF : F.IsHopfOver oM ψM U)
    (ht : IsTimed o oM i t b) (hb : 0 ≤ b) (hψ : ∀ p, b < |p.1| → ψM (i p) = ψ p.2)
    (hS : ∀ V : Set M, IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) V → V.Nonempty → ∃ z ∈ V, b < |t z|)
    {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {a : ∀ j, (N j).Space → Y}
    {a' : ∀ k, (N' k).Space → Y} {m : ∀ j, (N j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {m' : ∀ k, (N' k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (ha : IsHopfDivision N o ψ a m)
    (ha' : IsHopfDivision N' o ψ a' m') :
    ∃ (e : ∀ j, OpenPartialHomeomorph (ℝ × (N j).Space) M)
      (e' : ∀ k, OpenPartialHomeomorph (ℝ × (N' k).Space) M),
      IsMarkedSpace (N := N) (N' := N') F e e' (fun j => hopfMark (m j) U (e j))
        (fun k => hopfMark (m' k) U (e' k)) ∧
        (∀ j p, e j p = i (p.1 - b, a j p.2)) ∧ ∀ k p, e' k p = i (p.1 + b, a' k p.2) := by
  have hlt (r x : ℝ) : r < -1 * x ↔ x < -r := by rw [neg_one_mul, lt_neg]
  have hle (r x : ℝ) : r ≤ -1 * x ↔ x ≤ -r := by rw [neg_one_mul, le_neg]
  obtain ⟨e, he, hs, hd, hU⟩ := ha.exists_isMark hF ht hψ (ε := -1) (by norm_num)
  obtain ⟨e', he', hs', hd', hU'⟩ := ha'.exists_isMark hF ht hψ (ε := 1) (by norm_num)
  simp only [hlt, hle, neg_zero] at hs hU
  simp only [neg_one_mul, ← sub_eq_add_neg] at he
  simp only [one_mul] at he' hs' hU'
  have hA : ⋃ j, (e j).target = {z | t z < -b} := by
    simp only [← (e _).image_source_eq_target, (hs _).1]
    simpa using hU 0 le_rfl
  have hA' : ⋃ k, (e' k).target = {z | b < t z} := by
    simp only [← (e' _).image_source_eq_target, (hs' _).1]
    simpa using hU' 0 le_rfl
  have hAA (j : ι) (k : κ) : Disjoint (e j).target (e' k).target :=
    (disjoint_left.2 fun z (hz : t z < -b) (hz' : b < t z) => by linarith).mono
      ((subset_iUnion _ j).trans hA.le) ((subset_iUnion _ k).trans hA'.le)
  refine ⟨e, e', ⟨hM.hasIndexStep, fun j => (hs j).1, fun k => (hs' k).1, fun j => (hs j).2.1,
    fun k => (hs' k).2.1, fun j => (hs j).2.2, fun k => (hs' k).2.2, ?_, fun r hr => ?_,
    fun V hV hne => ?_⟩, he, he'⟩
  · rintro (j | k) (j' | k') hne
    · exact hd (ne_of_apply_ne _ hne)
    · exact hAA j k'
    · exact (hAA j' k).symm
    · exact hd' (ne_of_apply_ne _ hne)
  · refine (congrArg₂ (fun u v : Set M => IsCompact (u ∪ v)ᶜ) (hU r hr) (hU' r hr)).mpr ?_
    refine (congrArg IsCompact (Set.ext fun z => ?_)).mp (ht.isCompact_time (-(b + r)) (b + r))
    simp
  · obtain ⟨z, hz, h4⟩ := hS V hV hne
    refine ⟨z, hz, ?_⟩
    rcases lt_abs.1 h4 with h4 | h4
    · exact .inr (mem_iUnion.1 (hA'.ge h4))
    · exact .inl (mem_iUnion.1 (hA.ge (lt_neg_of_lt_neg h4)))

omit [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] in
/-- Parts whose marks are those of a Hopf map. -/
theorem Bordism.IsPart.isHopfPart {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
    {X : Bordism N N'} {V : Set M} {e g : ∀ i, ℝ × (N i).Space → M}
    {e' g' : ∀ k, ℝ × (N' k).Space → M} {m : ∀ i, (N i).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {m' : ∀ k, (N' k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {q : ∀ i, ℝ × (N i).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {q' : ∀ k, ℝ × (N' k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {a R} (h : X.IsPart F V g g' q q' a R)
    (hg : ∀ i p, g i p = e i p) (hg' : ∀ k p, g' k p = e' k p)
    (hq : ∀ i p, q i p = hopfMark (m i) U (g i) p)
    (hq' : ∀ k p, q' k p = hopfMark (m' k) U (g' k) p) : X.IsHopfPart F U V e e' m m' := by
  obtain rfl : g = e := funext fun i => funext (hg i)
  obtain rfl : g' = e' := funext fun k => funext (hg' k)
  obtain rfl : q = _ := funext fun i => funext (hq i)
  obtain rfl : q' = _ := funext fun k => funext (hq' k)
  exact ⟨a, R, h⟩

/-- **A four-manifold with a Hopf map**, with ends and a neck, is a composite, if each component of
a stratum has points far out. -/
theorem exists_isHopfPart [T2Space M] [Finite ι₁] [Finite ι₂] [Finite κ₁] [Finite κ₂]
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hF : F.IsHopfOver oM ψM U)
    (ht : IsTimed o oM i t b) (hb : 0 ≤ b) (hψ : ∀ p, b < |p.1| → ψM (i p) = ψ p.2)
    (hS : ∀ V : Set M, IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) V → V.Nonempty → ∃ z ∈ V, b < |t z|)
    (ha : IsHopfDivision (Sum.elim N₁ N₂) o ψ (Sum.rec a₁ a₂) (Sum.rec m₁ m₂))
    (ha' : IsHopfDivision (Sum.elim N₁' N₂') o ψ (Sum.rec a₁' a₂') (Sum.rec m₁' m₂'))
    (hK : K.IsHopf oZ ψZ k n) (hk : Bijective k) {c : OpenPartialHomeomorph (ℝ × Z) M}
    (hc : c.source = Ioo (-1) 1 ×ˢ univ)
    (hcs : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ c c.source)
    (hcs' : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ c.symm c.target)
    (hco : ∀ p ∈ c.source, (realLine.prod oZ).PreservesAt oM c p)
    (hψc : ∀ p ∈ c.source, ψM (c p) = ψZ p.2) (hct : ∀ p ∈ c.source, |t (c p)| ≤ b) {A B : Set M}
    (hcut : IsCut (fun _ : Unit => c) (fun j => j.elim : ∀ j : Empty,
      OpenPartialHomeomorph (ℝ × (noSlice j : FloerSlice).Space) M) A B) (hA : A.Nonempty)
    (hB : B.Nonempty) (h₁ : ∀ j s y, s < -b → i (s, a₁ j y) ∈ A)
    (h₂ : ∀ j s y, s < -b → i (s, a₂ j y) ∈ B) (h₁' : ∀ j s y, b < s → i (s, a₁' j y) ∈ A)
    (h₂' : ∀ j s y, b < s → i (s, a₂' j y) ∈ B) :
    ∃ (X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂'))
      (L : Bordism (Sum.elim N₁ noSlice) (Sum.elim N₁' fun _ : Unit => K))
      (R : Bordism (Sum.elim N₂ fun _ : Unit => K) (Sum.elim N₂' noSlice)) (left : _) (right : _)
      (d : _) (d' : _), X.IsComposite L R left right d d' ∧
      X.IsHopfPart F U univ (fun j p => i (p.1 - b, Sum.rec a₁ a₂ j p.2))
        (fun j p => i (p.1 + b, Sum.rec a₁' a₂' j p.2)) (Sum.rec m₁ m₂) (Sum.rec m₁' m₂') ∧
      L.IsHopfPart F U A (Sum.rec (fun j p => i (p.1 - b, a₁ j p.2)) fun j => j.elim)
        (Sum.rec (fun j p => i (p.1 + b, a₁' j p.2)) fun _ p => lateEnd c (p.1, k p.2))
        (Sum.rec m₁ fun j => j.elim) (Sum.rec m₁' fun _ => n) ∧
      R.IsHopfPart F U B
        (Sum.rec (fun j p => i (p.1 - b, a₂ j p.2)) fun _ p => earlyEnd c (p.1, k p.2))
        (Sum.rec (fun j p => i (p.1 + b, a₂' j p.2)) fun j => j.elim) (Sum.rec m₂ fun _ => n)
        (Sum.rec m₂' fun j => j.elim) := by
  obtain ⟨e, e', hE, he, he'⟩ := ha.exists_isMarkedSpace hM hF ht hb hψ hS ha'
  -- the neck
  have hkd : ∃ f : K.Space ≃ₜ Z, ∀ y, f y = k y := by
    obtain ⟨_, _, -, h1, -, -⟩ := hK
    exact ⟨(h1.diffeomorphOfBijective hk).toHomeomorph, fun _ => rfl⟩
  obtain ⟨f, hf⟩ := hkd
  obtain rfl : ⇑f = k := funext hf
  set c₁ : OpenPartialHomeomorph (ℝ × K.Space) M :=
    ((Homeomorph.refl ℝ).prodCongr f).toOpenPartialHomeomorph.trans c
  have hs₁ : c₁.source = Ioo (-1) 1 ×ˢ univ := by
    ext p
    exact ⟨fun hp => ⟨(hc.le hp.2).1, mem_univ _⟩, fun hp =>
      ⟨mem_univ _, hc.ge ⟨hp.1, mem_univ _⟩⟩⟩
  have ht₁ : c₁.target ⊆ c.target := inter_subset_left
  have hm₁ : IsMark F K c₁ (hopfMark n U c₁) := hK.isMark hF (c₀ := c) (fun _ _ => rfl)
    (fun p hp => PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ { c with
      contMDiffOn_toFun := hcs
      contMDiffOn_invFun := hcs' } hp.2) (fun p hp => hco _ hp.2) fun p hp => hψc _ hp.2
  have hcut₁ : IsCut (fun _ : Unit => c₁)
      (fun j => j.elim : ∀ j, OpenPartialHomeomorph (ℝ × (noSlice j : FloerSlice).Space) M) A B := {
    __ := hcut
    compl_eq := by
      refine hcut.compl_eq.trans (congrArg₂ (· ∪ ·) (iUnion_congr fun _ => ?_)
        (iUnion_congr fun j => j.elim))
      exact (f.surjective.range_comp fun y => c (0, y)).symm
    source_eq := fun _ => hs₁
    mem_left := fun _ r y => hcut.mem_left () r (f y)
    mem_right := fun _ r y => hcut.mem_right () r (f y)
    source_eq' := fun j => j.elim
    mem_right' := fun j => j.elim
    mem_left' := fun j => j.elim }
  -- the times of the ends
  have hlt (r : ℝ) (hr : r < 0) : b < |r - b| := lt_abs.2 (.inr (by linarith))
  have hlt' (r : ℝ) (hr : 0 < r) : b < |r + b| := lt_abs.2 (.inl (by linarith))
  have hte (j) (z : M) (hz : z ∈ (e j).target) : t z < -b := by
    obtain ⟨p, hp, rfl⟩ := (e j).image_source_eq_target.ge hz
    have hp : p.1 < 0 := (hE.source_incoming j).le hp
    rw [he, ht.time_apply _ (ht.mem_source _ (hlt _ hp))]
    linarith
  have hte' (j) (z : M) (hz : z ∈ (e' j).target) : b < t z := by
    obtain ⟨p, hp, rfl⟩ := (e' j).image_source_eq_target.ge hz
    have hp : 0 < p.1 := (hE.source_outgoing j).le hp
    rw [he', ht.time_apply _ (ht.mem_source _ (hlt' _ hp))]
    linarith
  have htc (z : M) (hz : z ∈ c₁.target) : |t z| ≤ b := by
    obtain ⟨p, hp, rfl⟩ := c.image_source_eq_target.ge (ht₁ hz)
    exact hct p hp
  have hd (j) : Disjoint c₁.target
      (Sum.elim (fun i => (e i).target) (fun k => (e' k).target) j) := by
    refine disjoint_left.2 fun z hz hz' => ?_
    have h1 := abs_le.1 (htc z hz)
    rcases j with j | j
    · linarith [hte j z hz']
    · linarith [hte' j z hz']
  have hin (j) {V : Set M}
      (h : ∀ s y, s < -b → i (s, (Sum.rec a₁ a₂ j : (Sum.elim N₁ N₂ j).Space → Y) y) ∈ V) :
      (e j).target ⊆ V := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := (e j).image_source_eq_target.ge hz
    have hp : p.1 < 0 := (hE.source_incoming j).le hp
    rw [he]
    exact h _ _ (by linarith)
  have hin' (j) {V : Set M}
      (h : ∀ s y, b < s → i (s, (Sum.rec a₁' a₂' j : (Sum.elim N₁' N₂' j).Space → Y) y) ∈ V) :
      (e' j).target ⊆ V := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := (e' j).image_source_eq_target.ge hz
    have hp : 0 < p.1 := (hE.source_outgoing j).le hp
    rw [he']
    exact h _ _ (by linarith)
  have hC : IsMarkedCut (N₁ := N₁) (N₂ := N₂) (N₁' := N₁') (N₂' := N₂') (K := fun _ : Unit => K) F
      e e' (fun j => hopfMark (N := Sum.elim N₁ N₂ j) (Sum.rec m₁ m₂ j) U (e j))
      (fun j => hopfMark (N := Sum.elim N₁' N₂' j) (Sum.rec m₁' m₂' j) U (e' j)) (fun _ => c₁)
      (fun _ => hopfMark n U c₁) A B := {
    __ := hE
    isCut := hcut₁
    nonempty_left := hA
    nonempty_right := hB
    isMark := fun _ => hm₁
    disjoint_neck := by
      rintro (j | j) (j' | j') hne
      · exact absurd rfl hne
      · exact hd j'
      · exact (hd j).symm
      · exact hE.disjoint (Sum.inr_injective.ne_iff.1 hne)
    incoming_inl := fun j => hin (.inl j) (h₁ j)
    incoming_inr := fun j => hin (.inr j) (h₂ j)
    outgoing_inl := fun j => hin' (.inl j) (h₁' j)
    outgoing_inr := fun j => hin' (.inr j) (h₂' j) }
  obtain ⟨X, L, R, left, right, d, d', a, a', a'', S, S', S'', h1, h2, h3, h4⟩ :=
    hC.exists_isComposite
  refine ⟨X, L, R, left, right, d, d', h1, ?_, ?_, ?_⟩
  · exact h2.isHopfPart he he' (fun _ _ => rfl) fun _ _ => rfl
  · exact h3.isHopfPart (Sum.rec (fun j => he (.inl j)) fun j => j.elim)
      (Sum.rec (fun j => he' (.inl j)) fun _ _ => rfl) (Sum.rec (fun _ _ => rfl) fun j => j.elim)
      (Sum.rec (fun _ _ => rfl) fun _ _ => rfl)
  · exact h4.isHopfPart (Sum.rec (fun j => he (.inr j)) fun _ _ => rfl)
      (Sum.rec (fun j => he' (.inr j)) fun j => j.elim) (Sum.rec (fun _ _ => rfl) fun _ _ => rfl)
      (Sum.rec (fun _ _ => rfl) fun j => j.elim)

end Composite

end FurtherProofs.Orbifold
