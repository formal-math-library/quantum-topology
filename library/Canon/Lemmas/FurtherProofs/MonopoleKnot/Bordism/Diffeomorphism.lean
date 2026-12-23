/-
The maps of diffeomorphic bordisms.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Exact
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Glue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.IsMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Isomorphic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Later
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Metrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Regular

/-!
# Diffeomorphic bordisms

A diffeomorphism of bordisms is the identity far out on the ends.  If the ends begin later, it is
the identity on the ends, and carries regular metrics and perturbations to such ones.  So the
monopoles on both bordisms are the same, and are counted by the same map of chains, up to a sign.

## Main definition

* `FurtherProofs.MonopoleKnot.Bordism.SignSystem.AgreesAlong σ σ' i s`: the orientations of the
  linearised equations on two bordisms correspond to each other.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.IsDiffeomorphism.exists_models`: spin-c structures on the
  bordisms with later ends.
* `FurtherProofs.MonopoleKnot.Bordism.IsDiffeomorphism.exists_isMap`: **diffeomorphic bordisms**
  have the same maps.
-/

open scoped Manifold ContDiff Topology
open Set Manifold
open FurtherProofs.AdmissibleFloer (mapOfMatrix)

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism

open InstantonKnot

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {X X' : Bordism Y Y'}
  {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}

/-- Along the diffeomorphism `i` the orientations `σ` and `σ'` of the linearised equations agree up
to the sign `s`. -/
def SignSystem.AgreesAlong (σ : X.SignSystem) (σ' : X'.SignSystem)
    (i : OpenPartialHomeomorph X.Space X'.Space) (s : ℤ) : Prop :=
  ∀ {X₁ X₂ : Bordism Y Y'} {i₁ : OpenPartialHomeomorph X₁.Space X.Space}
    {i₂ : OpenPartialHomeomorph X₂.Space X'.Space} (h₁ : X₁.IsDiffeomorphism X i₁)
    (h₂ : X₂.IsDiffeomorphism X' i₂) {N N'} (M₁ : X₁.Model N N') (M₂ : X₂.Model N N')
    {F : M₁.bundle.Transport M₂.bundle} {η}, F.IsFlat M₁.ends M₂.ends η →
      (∀ x, i₂ (F.map x) = i (i₁ x)) → ∀ {P₁ : M₁.bundle.Family Unit}
        {P₂ : M₂.bundle.Family Unit} (hP₁ : P₁.IsCylindrical M₁.ends)
        (hP₂ : P₂.IsCylindrical M₂.ends) (h : F.Carries P₁ P₂)
        (x : ∀ k, (slices N N' k).CriticalClass),
        h.transfer.isomorphism.IsTurned (σ'.sign h₂ M₂ hP₂ x) (σ.sign h₁ M₁ hP₁ x) s

/-- A structure which is carried along a compression of the ends is isomorphic to itself. -/
private theorem exists_isIso_of_agreesAlong {S S' : SpincStructure X.frame}
    {j : OpenPartialHomeomorph X.Space X.Space} (h : S.bundle.AgreesAlong S'.bundle j)
    (hs : j.source = univ) {r : ℝ} (hr : 0 < r) (hj : ∀ x, X.time x < r → j x = x) :
    ∃ g, S.bundle.IsIso S'.bundle (.refl X.Space) g := by
  obtain ⟨G, A, c, -, hc, h1⟩ := h.exists_normal hs
  have hD : IsOpen {x | X.time x < r} :=
    isOpen_lt X.isEndSystem.contMDiff.continuous continuous_const
  have hS (i : Fin 4) (x : X.Space) : S.frame.frame i x = S'.frame.frame i x :=
    congrFun₂ ((MetricFrame.isIdentification_refl_iff.1 S.isIdentification).trans
      (MetricFrame.isIdentification_refl_iff.1 S'.isIdentification).symm) i x
  have h2 (x : X.Space) (hx : x ∈ {x | X.time x < r}) :
      G.toFun x = 1 ∧ A.matrix x = 1 ∧ A.left x = 1 ∧ A.right x = 1 := by
    have h3 : j =ᶠ[𝓝 x] id := by
      filter_upwards [hD.mem_nhds hx] with y hy using hj y hy
    have h4 := h1 x fun i => by
      rw [h3.mfderiv_eq, mfderiv_id, hj x hx]
      exact hS i x
    rwa [hj x hx] at h4
  have h3 := SpincBundle.IsIso.of_isIdentification
    (isIdentification_stretch_regauge (S := S'.bundle) hD h2).1
  exact X.exists_isIso_refl_of_time_lt hr ((hc.trans h3.symm).mono
    (fun x hx => ⟨hs.ge (mem_univ x), (congrArg (· ∈ {x | X.time x < r}) (hj x hx)).mpr hx⟩)
      fun x hx => (hj x hx).symm)

/-- Structures on a bordism with later ends. -/
private theorem Structure.exists_model_later (S : X.Structure N N') {r : ℝ} {hr : 0 ≤ r}
    {j : OpenPartialHomeomorph (X.later hr).Space X.Space} (h : (X.later hr).IsDiffeomorphism X j)
    (hj : ∀ x, X.time x < 1 / 2 → j x = x) :
    ∃ (M : (X.later hr).Model N N') (g : X.Space → ℂ), M.bundle.AgreesAlong S.bundle j ∧
      M.bundle.IsIso S.bundle (.refl X.Space) g := by
  obtain ⟨F, hF, -, -⟩ := h.exists_structure N N'
  obtain ⟨M, g, hg⟩ := (F S).exists_model
  obtain ⟨f, hf⟩ := exists_isIso_of_agreesAlong (X := X) (S := (F S).toSpincStructure)
    (S' := S.toSpincStructure) (hF S) h.source_eq (by norm_num) hj
  exact ⟨M, _, hg.trans_agreesAlong (hF S),
    (hg.trans hf).mono (fun _ _ => ⟨trivial, trivial⟩) fun _ _ => rfl⟩

/-- Diffeomorphisms of bordisms become the identity on the ends if these begin later. -/
theorem IsDiffeomorphism.exists_models {j : OpenPartialHomeomorph X.Space X'.Space}
    (h : X.IsDiffeomorphism X' j) : ∃ (X₁ X₁' : Bordism Y Y')
      (i : OpenPartialHomeomorph X₁.Space X.Space) (i' : OpenPartialHomeomorph X₁'.Space X'.Space)
      (j₁ : OpenPartialHomeomorph X₁.Space X₁'.Space), X₁.IsInnerDiffeomorphism X i ∧
        X₁'.IsInnerDiffeomorphism X' i' ∧ X₁.IsDiffeomorphism X₁' j₁ ∧
        ∀ {N N'} (S : X.Structure N N') (S' : X'.Structure N N'),
          S.bundle.AgreesAlong S'.bundle j → ∃ (M : X₁.Model N N') (M' : X₁'.Model N N'),
            M.bundle.AgreesAlong S.bundle i ∧ M'.bundle.AgreesAlong S'.bundle i' ∧
            M.bundle.AgreesAlong M'.bundle j₁ ∧
            ∀ k p, 0 < (Sum.elim (fun _ => -1) (fun _ => 1) k : ℝ) * p.1 →
              j₁ (M.ends.map k p) = M'.ends.map k p := by
  choose a ha0 ha using h.exists_incoming
  choose b hb0 hb using h.exists_outgoing
  have hr : 0 ≤ ∑ i, a i + ∑ i, b i :=
    add_nonneg (Finset.sum_nonneg fun i _ => ha0 i) (Finset.sum_nonneg fun i _ => hb0 i)
  have har (i : Fin m) : a i ≤ ∑ i, a i + ∑ i, b i := (Finset.single_le_sum (fun i _ => ha0 i)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hb0 i))
  have hbr (i : Fin n) : b i ≤ ∑ i, a i + ∑ i, b i := (Finset.single_le_sum (fun i _ => hb0 i)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => ha0 i))
  generalize ∑ i, a i + ∑ i, b i = r at *
  have h1 (X : Bordism Y Y') : ∃ i : OpenPartialHomeomorph (X.later hr).Space X.Space,
      (X.later hr).IsInnerDiffeomorphism X i ∧ ∀ x, X.time x < 1 / 2 → i x = x := by
    obtain ⟨i, hs, ht, hi, h0, h1, h2⟩ := X.exists_isPositive_later hr
    exact ⟨i, ⟨⟨hi, hs, ht, fun k => ⟨1, zero_le_one, h1 k⟩, fun k => ⟨1, zero_le_one, h2 k⟩⟩,
      h1, h2⟩, h0⟩
  obtain ⟨i, hi, hi0⟩ := h1 X
  obtain ⟨i', hi', hi0'⟩ := h1 X'
  have h2 (k : Fin m) (p : ℝ × (Y k).Slice) (hp : p.1 < 0) :
      j (((X.later hr).incoming k).map p) = ((X'.later hr).incoming k).map p :=
    ha k (p.1 + -1 * r, p.2) (by linarith [har k])
  have h3 (k : Fin n) (p : ℝ × (Y' k).Slice) (hp : 0 < p.1) :
      j (((X.later hr).outgoing k).map p) = ((X'.later hr).outgoing k).map p :=
    hb k (p.1 + 1 * r, p.2) (by linarith [hbr k])
  refine ⟨X.later hr, X'.later hr, i, i', j, hi, hi', ⟨h.toIsPositive, h.source_eq, h.target_eq,
    fun k => ⟨0, le_rfl, fun p hp => h2 k p (by linarith)⟩, fun k => ⟨0, le_rfl, h3 k⟩⟩,
    fun S S' hS => ?_⟩
  obtain ⟨M, g, hM, hg⟩ := S.exists_model_later hi.toIsDiffeomorphism hi0
  obtain ⟨M', g', hM', hg'⟩ := S'.exists_model_later hi'.toIsDiffeomorphism hi0'
  refine ⟨M, M', hM, hM', (hg.trans_agreesAlong hS).trans_isIso hg'.symm, ?_⟩
  rintro (k | k) p hp
  · have hp : p.1 < 0 := neg_pos.1 (hp.trans_eq (neg_one_mul p.1))
    refine (congrArg j (M.map_incoming k p hp)).trans (Eq.trans ?_ (M'.map_incoming k p hp).symm)
    exact h2 k _ (by linarith)
  · have hp : 0 < p.1 := hp.trans_eq (one_mul p.1)
    refine (congrArg j (M.map_outgoing k p hp)).trans (Eq.trans ?_ (M'.map_outgoing k p hp).symm)
    exact h3 k _ (by linarith)

/-- Maps whose matrices agree up to a sign. -/
private theorem smul_mapOfMatrix_eq {α β : Type*} {f g : α → β → ℤ} {s : ℤˣ}
    (h : ∀ x y, f x y = s * g x y) : s • mapOfMatrix f = mapOfMatrix g := by
  have h1 : mapOfMatrix f = s • mapOfMatrix g := by
    refine Finsupp.lhom_ext fun x c => ?_
    have h2 : ∑ᶠ y, Finsupp.single y (f x y) = (s : ℤ) • ∑ᶠ y, Finsupp.single y (g x y) := by
      rw [smul_finsum]
      simp [h]
    simp [mapOfMatrix, h2, smul_comm c (s : ℤ), Units.smul_def]
  rw [h1, smul_smul, Int.units_mul_self, one_smul]

namespace IsDiffeomorphism

variable {X'' : Bordism Y Y'} {j : OpenPartialHomeomorph X.Space X'.Space}

theorem symm (h : X.IsDiffeomorphism X' j) : X'.IsDiffeomorphism X j.symm where
  toIsPositive := h.toIsPositive.symm
  source_eq := h.target_eq
  target_eq := h.source_eq
  exists_incoming i := by
    obtain ⟨r, hr, h1⟩ := h.exists_incoming i
    exact ⟨r, hr, fun p hp => h1 p hp ▸ j.left_inv (h.source_eq ▸ mem_univ _)⟩
  exists_outgoing i := by
    obtain ⟨r, hr, h1⟩ := h.exists_outgoing i
    exact ⟨r, hr, fun p hp => h1 p hp ▸ j.left_inv (h.source_eq ▸ mem_univ _)⟩

theorem trans (h : X.IsDiffeomorphism X' j) {j' : OpenPartialHomeomorph X'.Space X''.Space}
    (h' : X'.IsDiffeomorphism X'' j') : X.IsDiffeomorphism X'' (j.trans j') where
  toIsPositive := h.toIsPositive.trans h'.toIsPositive
  source_eq := by simp [h.source_eq, h'.source_eq]
  target_eq := by simp [h.target_eq, h'.target_eq]
  exists_incoming i := by
    obtain ⟨r, hr, h1⟩ := h.exists_incoming i
    obtain ⟨r', hr', h1'⟩ := h'.exists_incoming i
    exact ⟨r + r', add_nonneg hr hr', fun p hp =>
      (congrArg j' (h1 p (by linarith))).trans (h1' p (by linarith))⟩
  exists_outgoing i := by
    obtain ⟨r, hr, h1⟩ := h.exists_outgoing i
    obtain ⟨r', hr', h1'⟩ := h'.exists_outgoing i
    exact ⟨r + r', add_nonneg hr hr', fun p hp =>
      (congrArg j' (h1 p (by linarith))).trans (h1' p (by linarith))⟩

/-- **Diffeomorphic bordisms** have the same maps, up to a sign. -/
theorem exists_isMap (h : X.IsDiffeomorphism X' j) {σ : X.SignSystem} {σ' : X'.SignSystem}
    (hex : ∀ {X₁ : Bordism Y Y'} {N N'} (M : X₁.Model N N'), ∃ P : M.bundle.Family Unit,
      P.metric () = 1 ∧ P.IsOver M.ends ∧ (∀ m, ∃ k, P.neckTerm m = M.ends.endTerm k) ∧
        P.IsRegularOver M.ends (fun _ _ => ()) univ 0)
    (hinv : ∀ {X₁ : Bordism Y Y'} {i : OpenPartialHomeomorph X₁.Space X.Space}
      (hi : X₁.IsDiffeomorphism X i) {N N'} (M : X₁.Model N N') {P : M.bundle.Family Unit}
        (hP : P.IsOver M.ends) x, (σ.sign hi M hP.isCylindrical x).IsInvariant)
    (hσ : ∀ {i : OpenPartialHomeomorph X.Space X'.Space}, X.IsDiffeomorphism X' i →
      ∃ ε : ℤˣ, σ.AgreesAlong σ' i ε) :
    ∃ ε : ℤˣ, ∀ {N N'} (S : X.Structure N N') (S' : X'.Structure N N'),
      S.bundle.AgreesAlong S'.bundle j → ∃ f, S.IsMap σ f ∧ S'.IsMap σ' (ε • f) := by
  obtain ⟨X₁, X₂, i₁, i₂, j₁, h₁, h₂, hj₁, hM⟩ := h.exists_models
  obtain ⟨ε, hε⟩ := hσ ((h₁.toIsDiffeomorphism.symm.trans hj₁).trans h₂.toIsDiffeomorphism)
  refine ⟨ε, fun {N N'} S S' hS => ?_⟩
  obtain ⟨M₁, M₂, h1, h2, h3, h4⟩ := hM S S' hS
  obtain ⟨F, η, hF, hη⟩ := h3.exists_isFlat M₁.ends M₂.ends hj₁.source_eq hj₁.target_eq h4
  obtain ⟨P₁, h5, h6, h7, h8⟩ := hex M₁
  obtain ⟨P₂, h9, h10, -⟩ := hη.exists_carries h6 h5 h7
  refine ⟨_, ⟨X₁, i₁, h₁, M₁, P₁, h1, h6, h8, rfl⟩, X₂, i₂, h₂, M₂, P₂, h2, h9,
    hη.isRegularOver h9 h10 h8, smul_mapOfMatrix_eq fun x y => ?_⟩
  refine hη.number_eq h10 (hinv _ M₁ h6 _)
    (hε h₁.toIsDiffeomorphism h₂.toIsDiffeomorphism M₁ M₂ hη (fun x => ?_) h6.isCylindrical
      h9.isCylindrical h10 (limits x y))
  rw [hF]
  exact congrArg (fun y => i₂ (j₁ y)) (i₁.left_inv (h₁.source_eq ▸ mem_univ x)).symm

end IsDiffeomorphism

end FurtherProofs.MonopoleKnot.Bordism
