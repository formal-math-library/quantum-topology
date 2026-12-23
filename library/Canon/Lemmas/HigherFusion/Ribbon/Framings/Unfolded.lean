import Canon.Lemmas.HigherFusion.Ribbon.Framings.FromFrames
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Operators

/-!
# Solid framings without folds

A solid framing is injective on the tangent spaces of the walls and of their complement, but not on
those of the manifolds: at a wall it may fold them.  It has no folds if, locally, it is a continuous
injection of the tangent spaces of the manifolds, up to linear maps of `ℝ³` with a determinant that
is not negative.

## Main definitions

* `HigherFusion.WalledBundle.SolidFraming.IsUnfolded F`: the solid framing `F` has no folds.

## Main results

* `HigherFusion.WalledBundle.Chain.SolidFraming.isUnfolded_of_isUnfolded`: isomorphisms preserve
  solid framings without folds.
* `HigherFusion.ConstructibleBundle.isUnfolded_of_map_eq`: the solid framings of straightened
  bundles have no folds.
-/

open Set Filter Topology
open scoped Matrix ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube IsSmooth)
open ConstructibleBundle (isSmooth_pullParam isSmooth_unzipParam unzipPoint)

variable {P Q Q' R : ParameterSpace} {m n q : ℕ}

namespace WalledFamily

/-- The map `φ` of the tangent vectors has no fold near the point `w`: up to linear maps of `ℝ³`
with a determinant that is not negative, it is a continuous injection of the tangent spaces of the
manifolds. -/
def IsUnfoldedAt (W : WalledFamily Q) (φ : Q.Points W.dim × (Fin W.dim → ℝ) → Fin 3 → ℝ)
    (w : Q.Points W.dim) : Prop :=
  ∃ O ∈ 𝓝 w, ∃ ψ : Q.Points W.dim → Matrix (Fin 3) (Fin W.dim) ℝ,
    ContinuousOn ψ (W.space ∩ O) ∧ ∀ z ∈ W.space ∩ O,
      InjOn (ψ z *ᵥ ·) (tangentConeAt ℝ {y | (y, z.2) ∈ W.space} z.1) ∧
        ∃ A : Matrix (Fin 3) (Fin 3) ℝ, 0 ≤ A.det ∧
          ∀ v, (z, v) ∈ W.tangents → φ (z, v) = A *ᵥ (ψ z *ᵥ v)

variable {W : WalledFamily Q} {w : Q.Points W.dim}
  {φ : Q.Points W.dim × (Fin W.dim → ℝ) → Fin 3 → ℝ}

/-- Maps without folds pull back along continuous maps of the parameters. -/
theorem IsUnfoldedAt.pull {g : Q'.Point → Q.Point} (hg : Continuous g) {w : Q'.Points W.dim}
    (h : W.IsUnfoldedAt φ (w.1, g w.2)) :
    (W.pull g).IsUnfoldedAt (fun x => φ ((x.1.1, g x.1.2), x.2)) w := by
  obtain ⟨O, hO, ψ, hψ, h⟩ := h
  have hc : Continuous fun z : Q'.Points W.dim => ((z.1, g z.2) : Q.Points W.dim) :=
    continuous_fst.prodMk (hg.comp' continuous_snd)
  exact ⟨_, hc.continuousAt hO, fun z => ψ (z.1, g z.2), hψ.comp hc.continuousOn fun _ hz => hz,
    fun z hz => h _ hz⟩

/-- Maps without folds restrict to the part of the family over a set of parameters. -/
theorem IsUnfoldedAt.over {D : Set Q.Point} (h : W.IsUnfoldedAt φ w) :
    (W.inter {w | w.2 ∈ D}).IsUnfoldedAt φ w := by
  obtain ⟨O, hO, ψ, hψ, h⟩ := h
  have e : ∀ z : Q.Points W.dim, z.2 ∈ D → {y | (y, z.2) ∈ (W.inter {w | w.2 ∈ D}).space} =
      {y | (y, z.2) ∈ W.space} := fun z hz => Set.ext fun y => and_iff_left hz
  refine ⟨O, hO, ψ, hψ.mono fun z hz => ⟨hz.1.1, hz.2⟩, fun z hz => ?_⟩
  obtain ⟨hi, A, hA, hφ⟩ := h z ⟨hz.1.1, hz.2⟩
  exact ⟨(congrArg (fun S => InjOn (ψ z *ᵥ ·) (tangentConeAt ℝ S z.1)) (e z hz.1.2)).mpr hi, A, hA,
    fun v hv => hφ v ⟨hv.1.1, (congrArg (v ∈ tangentConeAt ℝ · z.1) (e z hz.1.2)).mp hv.2⟩⟩

/-- Only the values on tangent vectors matter. -/
theorem IsUnfoldedAt.congr {φ' : Q.Points W.dim × (Fin W.dim → ℝ) → Fin 3 → ℝ}
    (h : W.IsUnfoldedAt φ w) (e : EqOn φ' φ W.tangents) : W.IsUnfoldedAt φ' w := by
  obtain ⟨O, hO, ψ, hψ, h⟩ := h
  exact ⟨O, hO, ψ, hψ, fun z hz => ⟨(h z hz).1, (h z hz).2.imp fun _ hA =>
    ⟨hA.1, fun v hv => (e hv).trans (hA.2 v hv)⟩⟩⟩

variable {W' : WalledFamily Q'} {ρ : Q.Point → Q'.Point} {C : Set Q.Point}
  {f : Q.Points W.dim → Fin W'.dim → ℝ}

/-- Near a point the derivatives of a smooth map form a continuous family. -/
theorem IsSmoothMap.exists_hasFDerivWithinAt (hf : W.IsSmoothMap W' ρ C f) {w : Q.Points W.dim}
    (hw : w ∈ W.space) (hC : w.2 ∈ C) :
    ∃ O ∈ 𝓝 w, ∃ L : Q.Points W.dim → (Fin W.dim → ℝ) →L[ℝ] (Fin W'.dim → ℝ),
      ContinuousOn L ({z ∈ W.space | z.2 ∈ C} ∩ O) ∧ ∀ z ∈ {z ∈ W.space | z.2 ∈ C} ∩ O,
        HasFDerivWithinAt (fun y => f (y, z.2)) (L z) {y | (y, z.2) ∈ W.space} z.1 := by
  have e (z : Q.Points W.dim) : Q.ofVec (Q.toVec z) = z := Prod.ext rfl (Q.retract_vec z.2)
  have ht : Continuous (Q.toVec : Q.Points W.dim → _) :=
    continuous_fst.prodMk (Q.continuous_vec.comp' continuous_snd)
  set S := Q.ofVec ⁻¹' {z ∈ W.space | z.2 ∈ C}
  have hS (z : Q.Points W.dim) (hz : z ∈ {z ∈ W.space | z.2 ∈ C}) : Q.toVec z ∈ S :=
    (congrArg (· ∈ {z ∈ W.space | z.2 ∈ C}) (e z)).mpr hz
  obtain ⟨u, hu, -, -, D, hD, hc⟩ := (contDiffWithinAt_succ_iff_hasFDerivWithinAt' (n := 0)
    (by simp)).1 ((hf.contDiffOn _ (hS w ⟨hw, hC⟩)).of_le (by simp))
  obtain ⟨t, htw, hDc⟩ := (contDiffWithinAt_zero (hS w ⟨hw, hC⟩)).1 hc
  rw [insert_eq_of_mem (hS w ⟨hw, hC⟩)] at hu
  obtain ⟨N, hN, hNu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (inter_mem hu htw)
  refine ⟨_, ht.continuousAt hN, fun z => (D (Q.toVec z)).comp (.inl ℝ _ _),
    ContinuousOn.clm_comp (hDc.comp ht.continuousOn fun z hz =>
      ⟨hS z hz.1, (hNu ⟨hz.2, hS z hz.1⟩).2⟩) continuousOn_const, fun z hz => ?_⟩
  have hs : MapsTo (fun y => (y, Q.vec z.2)) {y | (y, z.2) ∈ W.space} S := fun y hy =>
    hS (y, z.2) ⟨hy, hz.1.2⟩
  exact ((hD _ (hNu ⟨hz.2, hS z hz.1⟩).1).comp (f := fun y => (y, Q.vec z.2)) z.1
    (hasFDerivAt_prodMk_left z.1 (Q.vec z.2)).hasFDerivWithinAt hs).congr
      (fun y _ => congrArg f (e (y, z.2)).symm) (congrArg f (e z).symm)

/-- Maps without folds pull back along isomorphisms. -/
theorem IsUnfoldedAt.comp {W' : WalledFamily Q} {f : Q.Points W.dim → Fin W'.dim → ℝ}
    {g : Q.Points W'.dim → Fin W.dim → ℝ} (hf : W.IsSmoothMap W' id C f)
    (hg : W'.IsSmoothMap W id C g) (hgf : ∀ z ∈ W.space, g (f z, z.2) = z.1)
    (hC : ∀ z ∈ W.space, z.2 ∈ C) {φ : Q.Points W.dim × (Fin W.dim → ℝ) → Fin 3 → ℝ}
    {φ' : Q.Points W'.dim × (Fin W'.dim → ℝ) → Fin 3 → ℝ}
    (hφ : ∀ x ∈ W.tangents, ∀ L : (Fin W.dim → ℝ) →L[ℝ] (Fin W'.dim → ℝ),
      HasFDerivWithinAt (fun y => f (y, x.1.2)) L {y | (y, x.1.2) ∈ W.space} x.1.1 →
        φ x = φ' ((f x.1, x.1.2), L x.2))
    {w : Q.Points W.dim} (hw : w ∈ W.space) (h : W'.IsUnfoldedAt φ' (f w, w.2)) :
    W.IsUnfoldedAt φ w := by
  obtain ⟨O', hO', ψ, hψ, h⟩ := h
  obtain ⟨O, hO, L, hL, hLf⟩ := hf.exists_hasFDerivWithinAt hw (hC w hw)
  have hc : ContinuousOn (fun z : Q.Points W.dim => ((f z, z.2) : Q.Points W'.dim)) W.space :=
    (hf.continuousOn_map.mono fun z hz => ⟨hz, hC z hz⟩).prodMk continuousOn_snd
  obtain ⟨N, hN, hNO⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hc w hw hO')
  let toMat : ((Fin W.dim → ℝ) →L[ℝ] (Fin W'.dim → ℝ)) →ₗ[ℝ] Matrix (Fin W'.dim) (Fin W.dim) ℝ :=
    LinearMap.toMatrix'.toLinearMap ∘ₗ ContinuousLinearMap.coeLM ℝ
  have hm : Continuous toMat := toMat.continuous_of_finiteDimensional
  have hv₀ (z : Q.Points W.dim) (v : Fin W.dim → ℝ) :
      (ψ (f z, z.2) * toMat (L z)) *ᵥ v = ψ (f z, z.2) *ᵥ L z v := by
    rw [← Matrix.mulVec_mulVec]
    exact congrArg _ (LinearMap.toMatrix'_mulVec _ _)
  refine ⟨O ∩ N, inter_mem hO hN, fun z => ψ (f z, z.2) * toMat (L z), ?_, fun z hz => ?_⟩
  · exact (continuous_fst.matrix_mul continuous_snd).comp_continuousOn
      ((hψ.comp (hc.mono inter_subset_left) fun z hz => ⟨hf.mapsTo z hz.1 (hC z hz.1),
        hNO ⟨hz.2.2, hz.1⟩⟩).prodMk (hm.comp_continuousOn (hL.mono fun z hz =>
          ⟨⟨hz.1, hC z hz.1⟩, hz.2.1⟩)))
  · have hz' : (f z, z.2) ∈ W'.space ∩ O' := ⟨hf.mapsTo z hz.1 (hC z hz.1), hNO ⟨hz.2.2, hz.1⟩⟩
    have hd := hLf z ⟨⟨hz.1, hC z hz.1⟩, hz.2.1⟩
    have hmap : MapsTo (fun y => f (y, z.2)) {y | (y, z.2) ∈ W.space} {y | (y, z.2) ∈ W'.space} :=
      fun y hy => hf.mapsTo (y, z.2) hy (hC _ hy)
    have hT : MapsTo (L z) (tangentConeAt ℝ {y | (y, z.2) ∈ W.space} z.1)
        (tangentConeAt ℝ {y | (y, z.2) ∈ W'.space} (f z)) := fun v hv =>
      tangentConeAt_mono hmap.image_subset (hd.mapsTo_tangent_cone hv)
    obtain ⟨hi, A, hA, hφ'⟩ := h _ hz'
    refine ⟨fun v hv v' hv' e => ?_, A, hA, fun v hv => ?_⟩
    · obtain ⟨U, hU, L', -, hL'⟩ := hg.exists_hasFDerivWithinAt hz'.1 (hC z hz.1)
      have hd' := hL' (f z, z.2) ⟨⟨hz'.1, hC z hz.1⟩, mem_of_mem_nhds hU⟩
      have hid := (hasFDerivWithinAt_id (𝕜 := ℝ) z.1 {y | (y, z.2) ∈ W.space}).congr
        (fun y hy => hgf (y, z.2) hy) (hgf z hz.1)
      have hu := (HasFDerivWithinAt.comp (f := fun y => f (y, z.2)) z.1 hd' hd hmap).unique_on hid
      have e' : L z v = L z v' := hi (hT hv) (hT hv') (((hv₀ z v).symm.trans e).trans (hv₀ z v'))
      exact (hu hv).symm.trans ((congrArg (L' (f z, z.2)) e').trans (hu hv'))
    · exact (hφ _ hv _ hd).trans ((hφ' _ ⟨hz'.1, hT hv.2⟩).trans
        (congrArg (A *ᵥ ·) (hv₀ z v).symm))

end WalledFamily

namespace WalledBundle

namespace SolidFraming

variable {B : WalledBundle P n}

/-- A solid framing has no folds. -/
def IsUnfolded (F : B.SolidFraming) : Prop :=
  ∀ j, ∀ w ∈ (B.unzip j).space, (B.unzip j).IsUnfoldedAt (F.map j) w

/-- Solid framings without folds pull back along smooth maps of the parameters. -/
theorem IsUnfolded.pull {F : B.SolidFraming} (hF : F.IsUnfolded) {g : R.Point → P.Point}
    (hg : IsSmooth g) : (F.pull g hg).IsUnfolded := fun j w hw =>
  (hF j (w.1, g w.2.1, w.2.2) hw).pull (isSmooth_pullParam hg j).continuous

/-- Solid framings without folds restrict along the operators of the simplex. -/
theorem IsUnfolded.reindex {F : B.SolidFraming} (hF : F.IsUnfolded)
    (θ : Fin (m + 1) →o Fin (n + 1)) : (F.reindex θ).IsUnfolded := fun j w hw =>
  (((hF (θ j) (unzipPoint θ j w) hw.1).pull (isSmooth_unzipParam θ j).continuous).over
    (D := overCube P j)).congr fun _ hx => F.reindexMap_of_mem θ hx.1.2

end SolidFraming

/-- Isomorphisms preserve solid framings without folds. -/
theorem Chain.SolidFraming.isUnfolded_of_isUnfolded {c : Chain P q n} (F : c.SolidFraming)
    {a b : Fin (q + 1)} (h : (F.framing b).IsUnfolded) : (F.framing a).IsUnfolded := fun j w hw =>
  .comp (c.isSmoothMap a b j) (c.isSmoothMap b a j)
    (fun z hz => (c.trans a b a j z hz).trans (c.refl a j z hz)) (fun _ hz => mem_overCube hz)
    (F.iso a b j) hw (h j _ ((c.isSmoothMap a b j).mapsTo w hw (mem_overCube hw)))

end WalledBundle

namespace ConstructibleBundle

variable {X : ConstructibleBundle P n}

/-- Let matrices `K` be joined to ones with a positive determinant by paths of such matrices.  The
solid framing that they and the frames give has no folds. -/
theorem isUnfolded_of_map_eq {F : X.shape.SolidFraming} {K : ∀ j : Fin (n + 1),
      (P.prod (cube j)).Points (X.unzip j).dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
    (hF : ∀ j, F.map j = (X.unzip j).tangentMap fun w => K j w 0)
    (hK : ∀ j : Fin (n + 1), ContinuousOn
      (fun z : (P.prod (cube j)).Points (X.unzip j).dim × unitInterval => K j z.1 z.2)
      ((X.unzip j).space ×ˢ univ))
    (hd : ∀ j, ∀ w ∈ (X.unzip j).space, ∀ t, 0 < t → 0 < (K j w t).det) : F.IsUnfolded := by
  refine fun j _ _ => ⟨univ, univ_mem, (X.unzip j).frame,
    (X.isManifold j).continuousOn.mono inter_subset_left, fun z hz =>
      ⟨(X.isManifold j).injOn z hz.1, K j z 0, ?_, fun _ hv =>
        (congrFun (hF j) _).trans (FramedFamily.tangentMap_of_mem hv)⟩⟩
  have hc : Continuous fun t => (K j z t).det := (continuousOn_univ.1 ((hK j).comp
    (continuous_const.prodMk continuous_id).continuousOn fun t _ => ⟨hz.1, trivial⟩)).matrix_det
  have h₀ : (0 : unitInterval) ∈ closure (Ioi 0) := by
    rw [closure_Ioi' ⟨1, zero_lt_one⟩]
    exact self_mem_Ici
  exact (isClosed_Ici.preimage hc).closure_subset_iff.2 (fun t ht => (hd j z hz.1 t ht).le) h₀

end ConstructibleBundle

end HigherFusion

end
