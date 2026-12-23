/-
Words with holomorphic coefficients as coordinates of the moduli space over a moving marking.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Coordinates.WordFamily
import Canon.Lemmas.FurtherProofs.LaszloGluing.Existence
import Canon.Lemmas.FurtherProofs.LaszloHitchin.ChartInverse
import Canon.Lemmas.FurtherProofs.LaszloHitchin.GluingUnique
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.WordChart
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.WordFamily
import Canon.Lemmas.FurtherProofs.LaszloHitchin.WordValues

/-!
# Charts of words

Near a word that glues an irreducible bundle on the conjugate of the curve of a marking, words with
holomorphic coefficients glue irreducible bundles on the conjugates of the curves of all markings of
a smooth family.  For suitable words the coefficients are coordinates of the moduli space.

## Main results

* `LaszloHitchin.exists_isWordMap`: the classes of the bundles.
* `LaszloHitchin.exists_isWordChart`: the coordinates.
-/

open Filter Topology FlatConnection QuantumRep.SUn LaszloRoute Set
open FurtherTheory.Faithful
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace LaszloRoute

variable {g N : ℕ} {P P' : Type*} {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (P → ℂ))}

/-- The words of a family of coefficients moved by a map. -/
theorem wordAt_map (f : P' → P) (p : P') :
    wordAt (L.map fun l => (l.1, l.2.1, fun p => l.2.2 (f p))) p = wordAt L (f p) := by
  simp only [wordAt, List.map_map, Function.comp_def]

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P']
  {h : P → SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : P → IrreducibleRep g N 0} {r : ℝ}
  {A B : P → ℂ → Matrix (Fin N) (Fin N) ℂ}

/-- Families of glued bundles can be moved by smooth maps. -/
theorem IsWordFamilyAt.comp {f : P' → P} {p₀ : P'} (hF : IsWordFamilyAt h (f p₀) L ρ r A B)
    (hf : ContDiffAt ℝ ∞ f p₀) :
    IsWordFamilyAt (fun p => h (f p)) p₀ (L.map fun l => (l.1, l.2.1, fun p => l.2.2 (f p)))
      (fun p => ρ (f p)) r (fun p => A (f p)) fun p => B (f p) where
  pos := hF.pos
  isGluingData := (hf.continuousAt.eventually hF.isGluingData).mono fun p hp => by
    rwa [wordAt_map]
  contDiffAt_value x i j := (hF.contDiffAt_value x i j).comp p₀ hf
  contDiffAt_upperHalfPlane z hz hz' i j :=
    ContDiffAt.comp (p₀, z) (g := fun q : P × ℂ => A q.1 q.2 i j)
      (f := fun q : P' × ℂ => (f q.1, q.2)) (hF.contDiffAt_upperHalfPlane z hz hz' i j)
      ((hf.comp (p₀, z) contDiffAt_fst).prodMk contDiffAt_snd)
  contDiffAt_disc i j :=
    ContDiffAt.comp (p₀, 0) (g := fun q : P × ℂ => B q.1 q.2 i j)
      (f := fun q : P' × ℂ => (f q.1, q.2)) (hF.contDiffAt_disc i j)
      ((hf.comp (p₀, 0) contDiffAt_fst).prodMk contDiffAt_snd)

/-- The words of a family glue the bundles. -/
theorem IsWordFamilyAt.eventually_glues {p₀ : P} (hF : IsWordFamilyAt h p₀ L ρ r A B) :
    ∀ᶠ p in 𝓝 p₀, Glues (h p) (ρ p).1 (wordAt L p) :=
  hF.isGluingData.mono fun _ hp => hp.isGluingOf hF.pos

/-- The classes of a family of glued bundles are smooth. -/
theorem IsWordFamilyAt.contMDiffAt_toModuli (Q : QuantumModuli g N 0) {p₀ : P}
    (hF : IsWordFamilyAt h p₀ L ρ r A B) : letI := Q.charted
    ContMDiffAt 𝓘(ℝ, P) (𝓡 (moduliDim g N)) ∞ (fun p => (ρ p).toModuli) p₀ := by
  let := Q.charted
  have := Q.isManifold
  refine IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff (two_pos.trans_le Q.two_le_genus)
    fun x i j => (ContDiffAt.congr_of_eventuallyEq (hF.contDiffAt_value x i j)
      (Eventually.of_forall fun p => ?_)).contMDiffAt
  rw [IrreducibleRep.holonomy, FreeGroup.lift_apply_of]
  rfl

end LaszloRoute

namespace LaszloHitchin

variable {g N : ℕ} {T E : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℝ T] [FiniteDimensional ℂ E]
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)}
  {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))}

/-- **The classes of the bundles glued by words** with holomorphic coefficients. -/
theorem exists_isWordMap (Q : QuantumModuli g N 0) (hN : 2 ≤ N) (hh : ∀ y, IsTeichmullerPoint (h y))
    (hs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (h y) x).1 i j)
    (hL : ∀ f ∈ L, Differentiable ℂ f.2.2) {y₀ : T} {x₀ : E} {ρ₀ : IrreducibleRep g N 0}
    (hw : Glues (h y₀) ρ₀.1 (wordAt L x₀)) :
    ∃ W B m, y₀ ∈ W ∧ x₀ ∈ B ∧ IsWordMap Q h hh W B L m ∧ m y₀ x₀ = ρ₀.toModuli := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  let L' := L.map fun l => (l.1, l.2.1, fun q : T × E => l.2.2 q.2)
  have hL' : ∀ q, wordAt L' q = wordAt L q.2 := wordAt_map Prod.snd
  have key : ∀ q (ρ₁ : IrreducibleRep g N 0), Glues (h q.1) ρ₁.1 (wordAt L q.2) →
      ∃ ρ r A D, ρ q = ρ₁ ∧ IsWordFamilyAt (fun q => h q.1) q L' ρ r A D ∧
        ∀ᶠ q in 𝓝 q, Glues (h q.1) (ρ q).1 (wordAt L q.2) := fun q ρ₁ h1 => by
    have := FiniteDimensional.complete ℝ T
    have := FiniteDimensional.complete ℂ E
    rw [← hL'] at h1
    obtain ⟨ρ, r, A, D, hρ, hF⟩ := exists_isWordFamilyAt (h := fun q : T × E => h q.1) hg hN
      (Eventually.of_forall fun q => hh q.1)
      (fun x i j => ((hs x i j).comp contDiff_fst).contDiffAt) (fun f hf => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hf
        exact ((contDiff_of_differentiable (hL l hl)).comp contDiff_snd).contDiffAt) h1
    exact ⟨ρ, r, A, D, hρ, hF, hF.eventually_glues.mono fun q hq => hL' q ▸ hq⟩
  obtain ⟨ρ, r, A, D, hρ₀, -, hF⟩ := key (y₀, x₀) ρ₀ hw
  obtain ⟨W, B, hW, hy₀, hB, hx₀, hWB⟩ := mem_nhds_prod_iff'.1 hF
  have hglue : ∀ q ∈ W ×ˢ B, Glues (h q.1) (ρ q).1 (wordAt L q.2) := fun q hq => hWB hq
  have hloc : ∀ q ∈ W ×ˢ B, ∃ ρ' r A D, IsWordFamilyAt (fun q => h q.1) q L' ρ' r A D ∧
      (fun q => (ρ q).toModuli) =ᶠ[𝓝 q] fun q => (ρ' q).toModuli := fun q hq => by
    obtain ⟨ρ', r, A, D, -, hF', hg'⟩ := key q _ (hglue q hq)
    refine ⟨ρ', r, A, D, hF', ?_⟩
    filter_upwards [hg', (hW.prod hB).mem_nhds hq] with q hq hqW
    exact toModuli_eq_of_glues hg (hh q.1) (fun _ _ => rfl) (hglue q hqW) hq
  refine ⟨W, B, fun y x => (ρ (y, x)).toModuli, hy₀, hx₀, ⟨hW, hB, hL, fun y hy x hx =>
    ⟨_, hglue (y, x) ⟨hy, hx⟩, rfl⟩, fun q hq => ?_, fun y hy x hx v => ?_⟩, congrArg _ hρ₀⟩
  · obtain ⟨ρ', r, A, D, hF', he⟩ := hloc q hq
    exact ((hF'.contMDiffAt_toModuli Q).congr_of_eventuallyEq he).contMDiffWithinAt
  · obtain ⟨ρ', r, A, D, hF', he⟩ := hloc (y, x) ⟨hy, hx⟩
    have h1 := hF'.comp (f := fun x' : E => (y, x')) (p₀ := x)
      (contDiffAt_const.prodMk contDiffAt_id)
    simp only [L', List.map_map, Function.comp_def, Prod.mk.eta, List.map_id'] at h1
    have he' : (fun x' => (ρ (y, x')).toModuli) =ᶠ[𝓝 x] fun x' => (ρ' (y, x')).toModuli :=
      (Continuous.prodMk_right y).continuousAt.eventually he
    have h2 : (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (fun x' => (ρ (y, x')).toModuli) x :
        E →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g N))) =
          mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (fun x' => (ρ' (y, x')).toModuli) x := he'.mfderiv_eq
    have h3 := h1.mfderiv_I_smul Q (hh y) (fun f hf => (hL f hf).differentiableAt) v
    rw [← he'.eq_of_nhds] at h3
    exact (DFunLike.congr_fun h2 _).trans (h3.trans (congrArg _ (DFunLike.congr_fun h2 v).symm))

omit [FiniteDimensional ℝ T] [FiniteDimensional ℂ E] in
/-- Word maps can be restricted. -/
theorem IsWordMap.mono {Q : QuantumModuli g N 0} {hh : ∀ y, IsTeichmullerPoint (h y)} {W W' : Set T}
    {B B' : Set E} {m : T → E → irreducibleModuli g N 0} (hm : IsWordMap Q h hh W B L m)
    (hW : IsOpen W') (hB : IsOpen B') (hW' : W' ⊆ W) (hB' : B' ⊆ B) :
    IsWordMap Q h hh W' B' L m where
  isOpen_left := hW
  isOpen_right := hB
  differentiable := hm.differentiable
  exists_glues y hy x hx := hm.exists_glues y (hW' hy) x (hB' hx)
  contMDiffOn := letI := Q.charted
    hm.contMDiffOn.mono (prod_mono hW' hB')
  mfderiv_I_smul y hy x hx := hm.mfderiv_I_smul y (hW' hy) x (hB' hx)

/-- Words with the same loop glue the same bundles. -/
theorem glues_congr {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : Rep g N}
    {w w' : List (RootFactor N)} (hw : ∀ s, s ≠ 0 → loopMatrix w' s = loopMatrix w s)
    (hρ : Glues h ρ w) : Glues h ρ w' := by
  obtain ⟨A, B, h1, h2, h3, h4, h5, h6⟩ := hρ
  refine ⟨A, B, h1, h2, h3, h4, h5, ?_⟩
  filter_upwards [h6, self_mem_nhdsWithin] with s hs hs0
  rw [hs, hw s hs0]

/-- **Charts of words**: through every irreducible class, over a moving marking. -/
theorem exists_isWordChart (Q : QuantumModuli g N 0) (hN : 2 ≤ N)
    (hh : ∀ y, IsTeichmullerPoint (h y))
    (hs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (h y) x).1 i j) (y₀ : T)
    (ρ₀ : IrreducibleRep g N 0) :
    ∃ (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ ×
      ((Fin ((N ^ 2 - 1) * (g - 1)) → ℂ) → ℂ))) (W : _) (B : _) (m : _),
      y₀ ∈ W ∧ 0 ∈ B ∧ IsWordChart Q h hh W B L m ∧ m y₀ 0 = ρ₀.toModuli := by
  let := Q.charted
  have := Q.isManifold
  have : NeZero N := ⟨by omega⟩
  have hg := Q.two_le_genus
  obtain ⟨w₀, hw₀⟩ := exists_glues hg (hh y₀) ρ₀.1
  obtain ⟨L, hL, hLw, hinj⟩ := exists_wordChart Q hN (hh y₀) hw₀
  have hLd : ∀ f ∈ L, Differentiable ℂ f.2.2 := fun f hf => by
    obtain ⟨α, β, j, h1⟩ := hL f hf
    rw [funext h1]
    fun_prop
  have hw := glues_congr hLw hw₀
  obtain ⟨W, B, m, hy₀, h0, hm, hm0⟩ := exists_isWordMap Q hN hh hs hLd hw
  obtain ⟨ρ, r, A, D, hρ, hF⟩ := exists_isWordFamilyAt
    (h := fun _ : Fin ((N ^ 2 - 1) * (g - 1)) → ℂ => h y₀) hg hN
    (Eventually.of_forall fun _ => hh y₀) (fun _ _ _ => contDiffAt_const)
    (fun f hf => (contDiff_of_differentiable (hLd f hf)).contDiffAt) hw
  have hi := hinj ρ r A D hF hρ
  have he : m y₀ =ᶠ[𝓝 0] fun x => (ρ x).toModuli := by
    filter_upwards [hF.eventually_glues, hm.isOpen_right.mem_nhds h0] with x hx hxB
    obtain ⟨ρ', h1, h2⟩ := hm.exists_glues y₀ hy₀ x hxB
    rw [← h2]
    exact toModuli_eq_of_glues hg (hh y₀) (fun _ _ => rfl) h1 hx
  have hd : 2 * Module.finrank ℂ (Fin ((N ^ 2 - 1) * (g - 1)) → ℂ) = moduliDim g N := by
    rw [Module.finrank_fin_fun]
  let M : (Fin ((N ^ 2 - 1) * (g - 1)) → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g N)) :=
    mfderiv 𝓘(ℝ, Fin ((N ^ 2 - 1) * (g - 1)) → ℂ) (𝓡 (moduliDim g N)) (m y₀) 0
  have hM : Function.Injective M := by
    rw [show M = _ from he.mfderiv_eq]
    exact hi
  obtain ⟨W', hW, B', hB, hWo, hBo, hy₀', h0', hC⟩ := exists_injOn_of_bijective hm.isOpen_left
    hm.isOpen_right hm.contMDiffOn hy₀ h0 ⟨hM,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := M.toLinearMap)
        (by rw [finrank_real_of_complex, hd, finrank_euclideanSpace_fin])).1 hM⟩
  exact ⟨L, W', B', m, hy₀', h0', ⟨hm.mono hWo hBo hW hB, hd, fun y hy => (hC y hy).1,
    fun y hy => (hC y hy).2⟩, hm0⟩

end LaszloHitchin

end
