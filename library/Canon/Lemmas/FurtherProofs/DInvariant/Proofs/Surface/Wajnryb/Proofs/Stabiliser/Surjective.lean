import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Stabiliser.ClassMoves
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Stabiliser.SurjectiveModel
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Twists.Inverse
import Canon.Surface.Wajnryb.Proofs.Algebra.Shift

/-!
# The stabiliser of the class of the first curve

On a closed oriented surface with twists about Humphries' curves satisfying Wajnryb's relations,
the square `U²` of the product up the chain carries the class of `c (2 g)` to that of `c 1` and
conjugates the twists of genus `g - 1` to twists of the group of the first curve.  So that group
is the whole stabiliser of the class of `c 1`.

## Main results

* `FurtherProofs.DInvariant.Surface.Wajnryb.upWord_sq_smul`: `U²` on the class of the last curve.
* `FurtherProofs.DInvariant.Surface.Wajnryb.Relations.upWord_sq_conj_mem_keepGroup`: `U²` on the
  twists.
* `FurtherProofs.DInvariant.Surface.Wajnryb.mem_of_smul_eq`: a subgroup holding the stabiliser,
  from genus two on.
* `FurtherProofs.DInvariant.Surface.Wajnryb.mem_curveGroup_of_smul_eq`: the stabiliser. -/

noncomputable section

open Set Function

open scoped Manifold ContDiff

open Canon.Skein.Torus renaming planeManifoldOrientation → planeOr

namespace FurtherProofs.DInvariant.Surface.Wajnryb

open _root_.Surface _root_.Surface.Wajnryb

open FurtherProofs.DInvariant

/-- Conjugation by the square of the product up the chain carries the twists of genus `g - 1` to
twists keeping the first curve. -/
theorem Relations.upWord_sq_conj_mem_keepGroup {G : Type*} [Group G] {g : ℕ} {x : ℕ → G}
    (R : Relations g x) {i : ℕ} (hi : i + 2 ≤ 2 * g) :
    upWord g x * upWord g x * x i * (upWord g x * upWord g x)⁻¹ ∈ keepGroup g x := by
  have hg := R.three_le
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have h13 : Commute (x 1) (x 3) := R.comm 1 3 le_rfl le_rfl (by omega)
    have h35 : Commute (x 3) (x 5) := R.comm 3 5 (by omega) le_rfl (by omega)
    have e : x 2 * x 1 * x 3 * x 2 * (x 4 * x 3 * x 5 * x 4) = shiftMover x := by
      simp only [shiftMover, skipMover, mul_assoc, h13.left_comm, h35.left_comm]
    rw [R.upWord_sq_conj_zero, e]
    simpa [lanternWord] using lanternWord_zero_mem_keepGroup (g := g) (x := x)
  · have e : upWord g x * upWord g x * x i * (upWord g x * upWord g x)⁻¹ = x (i + 2) := by
      calc upWord g x * upWord g x * x i * (upWord g x * upWord g x)⁻¹
          = upWord g x * (upWord g x * x i * (upWord g x)⁻¹) * (upWord g x)⁻¹ := by group
        _ = x (i + 2) := by
          rw [R.upWord_conj hpos (by omega), R.upWord_conj (by omega) (by omega)]
    rw [e]
    exact mem_keepGroup (by omega) hi

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
  {Sg : ClosedOriented S g} {c : ℕ → Set S} {T : ℕ → HomeoMod Sg.orientation (∅ : Set S)}

/-- The square of the product up the chain carries the class of the last curve to that of the
first. -/
theorem upWord_sq_smul (hg : 1 ≤ g) (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1))
    (hT : ∀ i, 1 ≤ i → i ≤ 2 * g → IsLeftDehnTwist Sg.orientation (c i) (T i))
    (h1 : IsSimpleClosedCurve (c 1)) (hl : IsSimpleClosedCurve (c (2 * g))) :
    (upWord g T * upWord g T) • CurveClass.mk (c (2 * g)) hl = CurveClass.mk (c 1) h1 := by
  set P : ℕ → HomeoMod Sg.orientation (∅ : Set S) := fun k => ((List.range' 1 k).map T).prod
  -- the inverse of an initial product carries the first curve where the product carries the last
  have key : ∀ k, 1 ≤ k → k ≤ 2 * g → ∀ hk : IsSimpleClosedCurve (c k),
      (P k)⁻¹ • CurveClass.mk (c 1) h1 = P k • CurveClass.mk (c k) hk := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base =>
      intro hg1 hk
      have e : P 1 = T 1 := by simp [P]
      rw [e, inv_smul_eq_iff, (hT 1 le_rfl hg1).smul_mk_self, (hT 1 le_rfl hg1).smul_mk_self]
    | succ k hk1 ih =>
      intro hk1' hk'
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hk := isSimpleClosedCurve_chain hc (i := m + 1) (by omega) (by omega)
      have e : ∀ n, P (n + 1) = P n * T (n + 1) := fun n => Relations.prod_range_succ n
      have hcomm : Commute (T (m + 1 + 1)) (P m) :=
        Relations.commute_prod_range fun i hi hi' => (hT _ (by omega) hk1').commute
          (hT i hi (by omega)) (isSimpleClosedCurve_chain hc hi (by omega))
          (disjoint_chain hc (by omega) hk1' hi (by omega) (by omega))
      have hstep : (T (m + 1 + 1))⁻¹ • CurveClass.mk (c (m + 1)) hk =
          T (m + 1) • CurveClass.mk (c (m + 1 + 1)) hk' := by
        rw [inv_smul_eq_iff, twist_succ_smul_twist hc hT (i := m + 1) (by omega) hk1' hk hk']
      rw [e (m + 1), mul_inv_rev, mul_smul, mul_smul, ih (by omega) hk,
        (hT _ (by omega) hk1').smul_mk_self, e m, mul_smul,
        (hT _ (by omega) (by omega)).smul_mk_self, ← mul_smul, hcomm.inv_left.eq, mul_smul, hstep,
        mul_smul]
  have h := key (2 * g) (by omega) le_rfl hl
  rw [inv_smul_eq_iff] at h
  rw [mul_smul]
  exact h.symm

/-- A subgroup with the twists other than that about `c 2`, the turn and the conjugates by `U²`
of the twists of genus `g - 1` contains every class fixing that of the first curve. -/
theorem mem_of_smul_eq (hg : 2 ≤ g) (hc : IsHumphriesSystem g c)
    (hex : ∀ i ∈ humphriesIndices g, ∃ τ, IsDehnTwist Sg.orientation ∅ (c i) τ)
    (hT : ∀ i, i ≤ 2 * g → IsLeftDehnTwist Sg.orientation (c i) (T i))
    (K : Subgroup (HomeoMod Sg.orientation (∅ : Set S)))
    (hK : ∀ i, i ≤ 2 * g → i ≠ 2 → T i ∈ K) (hflip : flipWord T ∈ K)
    (hshift : ∀ i ∈ humphriesIndices (g - 1),
      upWord g T * upWord g T * T i * (upWord g T * upWord g T)⁻¹ ∈ K)
    (h1 : IsSimpleClosedCurve (c 1)) {a : HomeoMod Sg.orientation (∅ : Set S)}
    (ha : a • CurveClass.mk (c 1) h1 = CurveClass.mk (c 1) h1) : a ∈ K := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  have hidx : ∀ {i}, i ≤ 2 * g → i ∈ humphriesIndices g :=
    DehnLickorish.mem_humphriesIndices_of_le hg
  have hscc : ∀ i, i ≤ 2 * g → IsSimpleClosedCurve (c i) := fun i hi =>
    (hc.isNonseparatingCurve i (hidx hi)).1
  classical
  choose τ hτ using hex
  let τ' : ℕ → Surface.Mod Sg.orientation (∅ : Set S) := fun i =>
    if h : i ∈ humphriesIndices g then τ i h else 1
  obtain ⟨M, Φ, hΦ, hM⟩ := Sg.exists_model_other
  have := hM.connectedSpace
  obtain ⟨e, he, -, hcore, hsys, -⟩ := DehnLickorish.exists_model_bands hΦ hc
    (τ := τ') fun i hi => by simpa only [τ', dif_pos hi] using hτ i hi
  -- the system on the model, made transverse
  let γ : ℕ → Canon.SimpleClosedCurve (𝓡 2) M.carrier := fun i =>
    if hi : i ∈ humphriesIndices g then (he ⟨i, hi⟩).parallel 0
    else (he ⟨1, hidx (by omega)⟩).parallel 0
  have hγ : ∀ i, i ∈ humphriesIndices g → (γ i).range = Φ '' c i := fun i hi => by
    rw [show γ i = (he ⟨i, hi⟩).parallel 0 from dif_pos hi]
    exact hcore ⟨i, hi⟩
  obtain ⟨d, hd, hmeet', hdisj⟩ := Transversality.exists_isTransverse_system M.orientation
    (humphriesIndices g) (R := humphriesMeets)
    (fun i j h => by unfold humphriesMeets at h ⊢; omega)
    (fun i h => by unfold humphriesMeets at h; omega)
    (fun i j k h₁ h₂ h₃ => by unfold humphriesMeets at h₁ h₂ h₃; omega) γ
    (fun i hi j hj h => by simpa only [hγ i hi, hγ j hj] using hsys.crossOnce i hi j hj h)
    (fun i hi j hj hne h => by simpa only [hγ i hi, hγ j hj] using hsys.disjoint i hi j hj hne h)
  have hmeet : ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, humphriesMeets i j →
      (d i).IsTransverse (d j) ∧ ((d i).range ∩ (d j).range).ncard = 1 := fun i hi j hj h => by
    refine ⟨(hmeet' i hi j hj h).1, ?_⟩
    rw [Set.ncard_def, (hmeet' i hi j hj h).2.encard_inter]
    rfl
  have hclass : ∀ i (hi : i ≤ 2 * g), (d i).curveClass =
      CurveClass.map Φ.toHomeomorph (CurveClass.mk (c i) (hscc i hi)) := fun i hi => by
    obtain ⟨h, hh, hr⟩ := hd i
    refine ((γ i).curveClass_eq_of_image hh.isCompactlyIsotopicToId hr.symm).symm.trans
      (CurveClass.mk_eq_mk_iff.2 ?_)
    rw [hγ i (hidx hi)]
    exact .refl _
  -- the groups of classes and their action
  set Ψ := modEquivOtherOfDiffeomorph Φ hΦ
  set Θ : Canon.MappingClassGroup M.orientation (∅ : Set M.carrier) →*
      HomeoMod Sg.orientation (∅ : Set S) :=
    (toHomeoMod Sg.orientation).comp Ψ.symm.toMonoidHom with hΘ
  have hsurj : Surjective Θ :=
    (Sg.bijective_toHomeoMod (by omega)).2.comp Ψ.symm.surjective
  have hact : ∀ (f : Canon.markedDiffeomorphismGroup M.orientation (∅ : Set M.carrier))
      (x : CurveClass S), CurveClass.map Φ.toHomeomorph
        (Θ (Canon.MappingClassGroup.mk M.orientation ∅ f) • x) =
      CurveClass.map (f : M.carrier ≃ₜ M.carrier) (CurveClass.map Φ.toHomeomorph x) := by
    intro f x
    set oM := Manifold.Orientation.ofOther M.orientation
    set F : diffeoGroup Sg.orientation (∅ : Set S) :=
      (diffeoGroupCongr Φ hΦ).symm ((diffeoGroupEquivOther oM ∅).symm f) with hF
    have h : Ψ (QuotientGroup.mk F) = Canon.MappingClassGroup.mk M.orientation ∅ f := by
      show modEquivOther oM (modCongr Φ hΦ (QuotientGroup.mk F)) = _
      rw [modCongr_mk, modEquivOther_mk, hF, MulEquiv.apply_symm_apply]
      exact congrArg (Canon.MappingClassGroup.mk M.orientation ∅)
        ((diffeoGroupEquivOther oM ∅).apply_symm_apply f)
    rw [← h, hΘ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Ψ.symm_apply_apply,
      toHomeoMod_mk, CurveClass.mk_smul, ← CurveClass.map_trans, ← CurveClass.map_trans]
    congr 1
    ext z
    show Φ (Φ.symm ((f : M.carrier ≃ₜ M.carrier) (Φ z))) = _
    rw [Φ.apply_symm_apply]
    rfl
  -- a positive band about a curve of the system goes to the inverse twist
  have htwist : ∀ i, i ≤ 2 * g → ∀ (b : ℝ × ℝ → M.carrier) (hb : Canon.IsAnnularBand (𝓡 2) b),
      Canon.IsOrientationPreserving planeOr M.orientation b →
      range (fun t : ℝ => b (t, 0)) = (d i).range →
      Θ (Canon.Band.twistClass M.orientation hb 1) = (T i)⁻¹ := by
    intro i hi b hb hp hr
    obtain ⟨θ, hθ⟩ := exists_isDehnTwist_of_twistClass Φ hΦ hb hp
    obtain ⟨b', hb', hp', hr', hθ'⟩ := exists_twistClass_of_isDehnTwist Φ hΦ hθ
    have e : Ψ θ = Canon.Band.twistClass M.orientation hb 1 := hθ'.trans
      (DehnLickorish.twistClass_eq_of_range_core hb' hb hp' hp
        (hr'.trans (image_preimage_eq _ Φ.surjective)) 1)
    rw [← e, hΘ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Ψ.symm_apply_apply,
      eq_comm, inv_eq_iff_eq_inv, ← map_inv]
    refine (hT i hi).eq_of_isotopic hθ.isLeftDehnTwist ?_
    have h : CurveClass.map Φ.toHomeomorph (CurveClass.mk (c i) (hscc i hi)) =
        CurveClass.mk (d i).range (d i).isSimpleClosedCurve_range := (hclass i hi).symm
    have h' := congrArg (CurveClass.map Φ.toHomeomorph.symm) h
    rw [← CurveClass.map_trans, Homeomorph.self_trans_symm, CurveClass.map_refl,
      CurveClass.map_mk, CurveClass.mk_eq_mk_iff, Homeomorph.image_symm] at h'
    rwa [hr]
  -- classes that agree on the model are realised exactly
  have hcarry : ∀ {i j : ℕ} (hi : i ≤ 2 * g) (hj : j ≤ 2 * g)
      (f : Canon.markedDiffeomorphismGroup M.orientation (∅ : Set M.carrier)),
      Θ (Canon.MappingClassGroup.mk M.orientation ∅ f) • CurveClass.mk (c i) (hscc i hi) =
        CurveClass.mk (c j) (hscc j hj) →
      ∃ f' : Canon.markedDiffeomorphismGroup M.orientation (∅ : Set M.carrier),
        Canon.MappingClassGroup.mk M.orientation ∅ f' =
          Canon.MappingClassGroup.mk M.orientation ∅ f ∧
        (f' : M.carrier ≃ₜ M.carrier) '' (d i).range = (d j).range := by
    intro i j hi hj f h
    set x := (d i).mapDiffeomorph (Transitivity.toDiffeomorph f)
    have hx : x.range = (f : M.carrier ≃ₜ M.carrier) '' (d i).range :=
      (d i).range_mapDiffeomorph _
    have hne : IsPreconnected x.rangeᶜ := by
      obtain ⟨k, hk, hkr⟩ := hd i
      obtain ⟨φ, hφ⟩ := hk.exists_diffeomorph
      rw [hx, hkr, ← hφ, hγ i (hidx hi), image_image, image_image]
      exact ((hc.isNonseparatingCurve i (hidx hi)).image (Φ.toHomeomorph.trans
        (φ.toHomeomorph.trans (f : M.carrier ≃ₜ M.carrier)))).2.isPreconnected
    have hxd : x.curveClass = (d j).curveClass := by
      have h' := congrArg (CurveClass.map Φ.toHomeomorph) h
      rw [hact, ← hclass i hi, ← hclass j hj] at h'
      refine Eq.trans ?_ h'
      exact CurveClass.mk_eq_mk_iff.2 (hx ▸ .refl _)
    obtain ⟨k, hk, him⟩ := Canon.exists_isCompactlyIsotopicToId_forall_image_eq M.orientation
      (x := fun _ : Fin 1 => x) (y := fun _ => d j)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => hne)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun i j _ => Subsingleton.elim i j) fun _ => hxd
    obtain ⟨K, hK, hK1⟩ :=
      Transitivity.exists_mk_eq_one_of_isIsotopicToIdIn M.orientation hk.isIsotopicToIdIn_univ
    refine ⟨K * f, by rw [map_mul, hK1, one_mul], ?_⟩
    rw [show ⇑((K * f : Canon.markedDiffeomorphismGroup M.orientation (∅ : Set M.carrier)) :
        M.carrier ≃ₜ M.carrier) = (K : M.carrier ≃ₜ M.carrier) ∘ (f : M.carrier ≃ₜ M.carrier)
        from rfl, image_comp, ← hx, hK]
    exact him 0
  set W := K.comap Θ with hW
  -- the inputs on the model
  have hH : ∀ i ∈ humphriesIndices g, i ≠ 2 → ∀ (b : ℝ × ℝ → M.carrier)
      (hb : Canon.IsAnnularBand (𝓡 2) b), Canon.IsOrientationPreserving planeOr M.orientation b →
      range (fun t => b (t, 0)) = (d i).range →
      Canon.Band.twistClass M.orientation hb 1 ∈ W := by
    intro i hi hi2 b hb hp hr
    rw [humphriesIndices, if_pos hg, Finset.mem_range] at hi
    rw [hW, Subgroup.mem_comap, htwist i (by omega) b hb hp hr]
    exact inv_mem (hK i (by omega) hi2)
  have hchain : IsCurveChain fun i : Fin (2 * g) => c (i + 1) :=
    ⟨fun i => hscc _ (by omega),
      fun i j h => hc.crossOnce _ (hidx (by omega)) _ (hidx (by omega)) (.inl ⟨by omega, by omega⟩),
      fun i j h => hc.disjoint _ (hidx (by omega)) _ (hidx (by omega)) (by omega)
        (by unfold humphriesMeets; omega)⟩
  obtain ⟨m, hm⟩ := hsurj (upWord g T * upWord g T)
  obtain ⟨f₀, rfl⟩ := Canon.MappingClassGroup.mk_surjective M.orientation ∅ m
  obtain ⟨U, hU, hUi⟩ := hcarry (le_refl (2 * g)) (show 1 ≤ 2 * g by omega) f₀
    (by rw [hm]; exact upWord_sq_smul (by omega) hchain (fun i _ hi => hT i hi) _ _)
  have hR : ∀ i ∈ humphriesIndices (g - 1), ∀ (b : ℝ × ℝ → M.carrier)
      (hb : Canon.IsAnnularBand (𝓡 2) b), Canon.IsOrientationPreserving planeOr M.orientation b →
      range (fun t => b (t, 0)) = (U : M.carrier ≃ₜ M.carrier) '' (d i).range →
      Canon.Band.twistClass M.orientation hb 1 ∈ W := by
    intro i hi b hb hp hr
    obtain ⟨b₀, hb₀, hb₀c, hb₀p⟩ :=
      (d i).exists_band M.orientation Canon.Skein.Torus.planeOrientation
    have hr₀ : range (fun t : ℝ => b₀ (t, 0)) = (d i).range := congrArg range (funext hb₀c)
    have hi' : i + 2 ≤ 2 * g := by
      unfold humphriesIndices at hi
      split at hi <;> simp at hi <;> omega
    rw [hW, Subgroup.mem_comap,
      DehnLickorish.twistClass_eq_conj U hb hb₀ hp hb₀p (hr.trans (by rw [hr₀])), map_mul,
      map_mul, map_inv, hU, hm, htwist i (by omega) b₀ hb₀ hb₀p hr₀]
    have h := inv_mem (hshift i hi)
    simpa [mul_assoc] using h
  obtain ⟨b₁, hb₁, hb₁c, hb₁p⟩ :=
    (d 1).exists_band M.orientation Canon.Skein.Torus.planeOrientation
  obtain ⟨b₂, hb₂, hb₂c, hb₂p⟩ :=
    (d 2).exists_band M.orientation Canon.Skein.Torus.planeOrientation
  obtain ⟨ht, hcard⟩ := hmeet 1 (hidx (by omega)) 2 (hidx (by omega)) (.inl ⟨le_rfl, rfl⟩)
  obtain ⟨r, v, hr, hv, hrv⟩ := exists_reversing_turn ht hcard hb₁ hb₁p
    (congrArg range (funext hb₁c)) hb₂ hb₂p (congrArg range (funext hb₂c))
  have hrW : Canon.MappingClassGroup.mk M.orientation ∅ r ∈ W := by
    refine Subgroup.zpowers_le.2 ?_ hr
    rw [hW, Subgroup.mem_comap, map_mul, map_mul, map_mul,
      htwist 1 (by omega) b₁ hb₁ hb₁p (congrArg range (funext hb₁c)),
      htwist 2 (by omega) b₂ hb₂ hb₂p (congrArg range (funext hb₂c))]
    simpa [flipWord, mul_assoc] using inv_mem hflip
  -- the class
  obtain ⟨m, rfl⟩ := hsurj a
  obtain ⟨f₁, rfl⟩ := Canon.MappingClassGroup.mk_surjective M.orientation ∅ m
  obtain ⟨f, hf, hfi⟩ := hcarry (show 1 ≤ 2 * g by omega) (show 1 ≤ 2 * g by omega) f₁ ha
  rw [← hf]
  exact mk_mem_of_image_eq hg hM hmeet hdisj hH U hUi hR hrW hv hrv f hfi

/-- **The stabiliser of the class of the first curve**: a class fixing it is a word in the twists
about the curves disjoint from it and the turn. -/
theorem mem_curveGroup_of_smul_eq (hc : IsHumphriesSystem g c)
    (hex : ∀ i ∈ humphriesIndices g, ∃ τ, IsDehnTwist Sg.orientation ∅ (c i) τ)
    (hT : ∀ i, i ≤ 2 * g → IsLeftDehnTwist Sg.orientation (c i) (T i)) (R : Relations g T)
    (h1 : IsSimpleClosedCurve (c 1)) {a : HomeoMod Sg.orientation (∅ : Set S)}
    (ha : a • CurveClass.mk (c 1) h1 = CurveClass.mk (c 1) h1) : a ∈ curveGroup g T := by
  have hg := R.three_le
  refine mem_of_smul_eq (by omega) hc hex hT _ (fun i hi hi2 => keepGroup_le_curveGroup ?_)
    flipWord_mem_curveGroup (fun i hi => keepGroup_le_curveGroup
      (R.upWord_sq_conj_mem_keepGroup ?_)) h1 ha
  · rcases (show i = 0 ∨ i = 1 ∨ 3 ≤ i by omega) with rfl | rfl | h
    · exact zero_mem_keepGroup
    · exact one_mem_keepGroup
    · exact mem_keepGroup h hi
  · rw [humphriesIndices, if_pos (by omega : 2 ≤ g - 1), Finset.mem_range] at hi
    omega

end FurtherProofs.DInvariant.Surface.Wajnryb
