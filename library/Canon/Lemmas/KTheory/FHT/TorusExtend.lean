/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.TorusKernel
import Canon.Lemmas.KTheory.Sections.HalfSpace
import Canon.Lemmas.KTheory.Sections.WallSigns

/-!
# From the classes of the coordinate space to those of the torus

The classes of the whole coordinate space go to those of the target of a lattice quotient through
the open cell.  The map kills exactly the relations of the unit translations, so it is invariant
under all integer translations, and on the classes of a bounded convex open set on which the
quotient is an open embedding it is the extension by zero along the quotient.

## Main definitions

* `KTheory.CompactOperatorBundle.toTorus`: the map.

## Main results

* `KTheory.CompactOperatorBundle.toTorus_eq_zero_iff`: its kernel.
* `KTheory.CompactOperatorBundle.toTorus_translate`: the invariance under translations.
* `KTheory.CompactOperatorBundle.toTorus_boxPush`, `toTorus_pushK`: its values on open sets.
-/

open Topology Function Set

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X X' H P P' : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle G X' H P'}

/-- Two maps of twistings over one map with equal composites with a third map are equal. -/
theorem IsBundleMap.eq_of_comp_eq {X'' P'' : Type*} [TopologicalSpace X''] [MulAction G X'']
    [ContinuousSMul G X'']
    [TopologicalSpace P''] [MulAction G P''] {τ'' : CompactOperatorBundle G X'' H P''}
    {f : X'' → X'} {F F' : P'' → P'} {p : X' → X} {Fp : P' → P} (hF : IsBundleMap τ'' τ' f F)
    (hF' : IsBundleMap τ'' τ' f F') (hp : IsBundleMap τ' τ p Fp) (h : Fp ∘ F = Fp ∘ F') :
    F = F' := by
  funext q
  obtain ⟨u, hu⟩ := τ'.exists_act_eq (F q) (F' q) ((hF.proj_map q).trans (hF'.proj_map q).symm)
  have h1 : τ.act (Fp (F q)) u = Fp (F q) := by
    rw [← hp.map_act, hu]
    exact (congrFun h q).symm
  rw [← hu, (τ'.act_eq_self_iff (F q) u).2 ((τ.act_eq_self_iff (Fp (F q)) u).1 h1)]

variable [IsTopologicalGroup G] [CompactSpace G]
  [T2Space X]

/-- Extensions by zero along equal maps are equal. -/
theorem IsBundleMap.pushK_congr {f f₁ : X' → X} {F F₁ : P' → P} {S : SubMulAction G X}
    {S' : SubMulAction G X'} (hb : IsBundleMap τ' τ f F) (hb₁ : IsBundleMap τ' τ f₁ F₁)
    (hf : f = f₁) (hF : F = F₁) (h : MapsTo f S' S) (ho : IsOpenEmbedding (h.restrict f S' S))
    (h₁ : MapsTo f₁ S' S) (ho₁ : IsOpenEmbedding (h₁.restrict f₁ S' S)) (j : ℕ)
    (x : τ'.PartK S' j) : hb.pushK h ho j x = hb₁.pushK h₁ ho₁ j x := by
  subst hf; subst hF; rfl

variable {ι Q : Type*} [TopologicalSpace Q] [MulAction G Q] [Fintype ι] [DecidableEq ι]
  {σ : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) H Q}
  {p : WithTrivialAction G (ι → ℝ) → X} {K : ι → SubMulAction G X} {Fπ : Q → P}
  (hπ : IsBundleMap σ τ p Fπ) (hp : IsLatticeQuotient p K) [LocallyCompactSpace X]
  {T : ι → WithTrivialAction G (ι → ℝ) → WithTrivialAction G (ι → ℝ)} {Ft : ι → Q → Q}
  (hT : ∀ c, IsBundleMap σ σ (T c) (Ft c))
  (hTc : ∀ c x i, (T c x).out i = x.out i + (Pi.single c (1 : ℝ) : ι → ℝ) i)
  (hTπ : ∀ c, Fπ ∘ Ft c = Fπ) (hσ : σ.HalfBoxesVanish)

include hp in
omit [DecidableEq ι] [T2Space X] [LocallyCompactSpace X] [ContinuousSMul G X]
  [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace G] in
/-- The piece of the open cell is open. -/
theorem isOpen_piece_cell : IsOpen (piece K (∅ : Finset ι) ∅ : Set X) := by
  rw [show (piece K (∅ : Finset ι) ∅ : Set X) = ⋂ i, (K i : Set X)ᶜ from Set.ext fun x => by
    simp [mem_piece]]
  exact isOpen_iInter_of_finite fun i => (hp.isClosed i).isOpen_compl

/-- **From the classes of the coordinate space to those of the torus**, through the open cell. -/
def toTorus (j : ℕ) :
    σ.PartK (coordBox (axisBox (∅ : Finset ι) univ)) j →+ τ.PartK ⊤ j :=
  (τ.pushTop (isOpen_piece_cell hp) j).comp
    (AddEquiv.ofBijective (toSubspace hπ hp ∅ j)
      (bijective_toSubspace hπ hp hσ ∅ j)).symm.toAddMonoidHom

omit [LocallyCompactSpace X] in
theorem toTorus_toSubspace (j : ℕ) (x : τ.PartK (piece K ∅ ∅) j) :
    toTorus hπ hp hσ j (toSubspace hπ hp ∅ j x) = τ.pushTop (isOpen_piece_cell hp) j x :=
  congrArg (τ.pushTop (isOpen_piece_cell hp) j)
    ((AddEquiv.ofBijective (toSubspace hπ hp ∅ j)
      (bijective_toSubspace hπ hp hσ ∅ j)).symm_apply_apply x)

include hT hTc hTπ in
/-- **The kernel is the relations of the unit translations.** -/
theorem toTorus_eq_zero_iff
    (hinj : ∀ (C : Finset ι) (i : ι) (j : ℕ), i ∉ C → ∀ x,
      x - unitShift hT hTc ∅ j i x ∈ shiftRelations (unitShift hT hTc ∅ j) C →
        x ∈ shiftRelations (unitShift hT hTc ∅ j) C)
    {j : ℕ} (hj : Fintype.card ι ≤ j)
    (w : σ.PartK (coordBox (axisBox (∅ : Finset ι) univ)) j) :
    toTorus hπ hp hσ j w = 0 ↔
      w ∈ shiftRelations (unitShift hT hTc ∅ j) Finset.univ := by
  obtain ⟨x, rfl⟩ := (bijective_toSubspace hπ hp hσ ∅ j).2 w
  rw [toTorus_toSubspace, ← pushK_cell_eq_zero_iff hπ hp hT hTc hTπ hσ hinj Finset.univ hj x]
  have htop : (piece K (Finset.univ : Finset ι) ∅ : Set X) ⊆ (⊤ : SubMulAction G X) :=
    fun _ _ => trivial
  have ho : IsOpenEmbedding (Set.inclusion htop) := by
    refine IsOpenEmbedding.inclusion htop ?_
    rw [show (piece K (Finset.univ : Finset ι) ∅ : Set X) = univ from
      eq_univ_of_forall fun y => ⟨fun _ h => absurd h (Finset.notMem_empty _),
        fun i hi => absurd (Finset.mem_univ i) hi⟩]
    exact isOpen_univ.preimage continuous_subtype_val
  have hb := τ.isBundleMap_id.bijective_pushK htop ho (fun y => ⟨⟨y.1,
    fun _ h => absurd h (Finset.notMem_empty _), fun i hi => absurd (Finset.mem_univ i) hi⟩,
      rfl⟩) j
  rw [← map_eq_zero_iff _ hb.1]
  exact iff_of_eq (congrArg (· = 0) ((τ.isBundleMap_id.pushK_pushK τ.isBundleMap_id htop ho
    (piece_subset (K := K) (Finset.empty_subset _) ∅)
    (isOpenEmbedding_piece hp.isClosed (Finset.empty_subset _) ∅)
    (IsOpenEmbedding.inclusion (fun _ _ => trivial)
      ((isOpen_piece_cell hp).preimage continuous_subtype_val)) j x).symm))

omit [T2Space X] [LocallyCompactSpace X] [Fintype ι] in
/-- A translation takes the whole coordinate space to itself. -/
theorem add_mem_whole (v : ι → ℝ) (i : ι) (r : ℝ) :
    r + v i ∈ axisBox (∅ : Finset ι) univ i ↔ r ∈ axisBox (∅ : Finset ι) univ i := by
  simp [axisBox]

omit [T2Space X] [LocallyCompactSpace X] [Fintype ι] in
include hπ in
/-- Translations of the whole coordinate space compose. -/
theorem translateK_translateK_whole {u v w : ι → ℝ}
    {f g h : WithTrivialAction G (ι → ℝ) → WithTrivialAction G (ι → ℝ)} {A B C : Q → Q}
    (hf : ∀ x i, (f x).out i = x.out i + u i) (ha : IsBundleMap σ σ f A)
    (hg : ∀ x i, (g x).out i = x.out i + v i) (hb : IsBundleMap σ σ g B)
    (hh : ∀ x i, (h x).out i = x.out i + w i) (hc : IsBundleMap σ σ h C) (huv : u + v = w)
    (hABC : Fπ ∘ B ∘ A = Fπ ∘ C) (j : ℕ)
    (x : σ.PartK (coordBox (axisBox (∅ : Finset ι) univ)) j) :
    σ.translateK hg hb (add_mem_whole v) j (σ.translateK hf ha (add_mem_whole u) j x) =
      σ.translateK hh hc (add_mem_whole w) j x := by
  have hgf : g ∘ f = h := funext fun y => funext fun i => by
    show (g (f y)).out i = (h y).out i
    rw [hg, hf, hh, ← huv, Pi.add_apply, add_assoc]
  have hb₂ : IsBundleMap σ σ h (B ∘ A) := hgf ▸ hb.comp ha
  have hBA : B ∘ A = C := hb₂.eq_of_comp_eq hc hπ hABC
  rw [translateK, translateK, translateK]
  exact (hb.pushK_pushK ha (mapsTo_translation hg (add_mem_whole v))
    (isOpenEmbedding_translation hg (add_mem_whole v))
    (mapsTo_translation hf (add_mem_whole u)) (isOpenEmbedding_translation hf (add_mem_whole u))
    ((isOpenEmbedding_translation hg (add_mem_whole v)).comp
      (isOpenEmbedding_translation hf (add_mem_whole u))) j x).trans
    ((hb.comp ha).pushK_congr hc hgf hBA _ _ _ _ j x)

/-- The integer translations that change no image in the torus. -/
private def Invariant (j : ℕ) (m : ι → ℤ) : Prop :=
  ∀ (f : WithTrivialAction G (ι → ℝ) → WithTrivialAction G (ι → ℝ)) (F : Q → Q)
    (hb : IsBundleMap σ σ f F) (hf : ∀ x i, (f x).out i = x.out i + (m i : ℝ)), Fπ ∘ F = Fπ →
    ∀ w, toTorus hπ hp hσ j
      (σ.translateK (v := fun i => (m i : ℝ)) hf hb (add_mem_whole fun i => (m i : ℝ)) j w) =
        toTorus hπ hp hσ j w

include hT hTc hTπ in
/-- One more unit translation. -/
private theorem invariant_add_single_iff
    (hinj : ∀ (C : Finset ι) (i : ι) (j : ℕ), i ∉ C → ∀ x,
      x - unitShift hT hTc ∅ j i x ∈ shiftRelations (unitShift hT hTc ∅ j) C →
        x ∈ shiftRelations (unitShift hT hTc ∅ j) C)
    (hex : ∀ m : ι → ℤ, ∃ f F, IsBundleMap σ σ f F ∧
      (∀ x i, (f x).out i = x.out i + (m i : ℝ)) ∧ Fπ ∘ F = Fπ)
    {j : ℕ} (hj : Fintype.card ι ≤ j) (c : ι) (m : ι → ℤ) :
    Invariant hπ hp hσ j (m + Pi.single c 1) ↔ Invariant hπ hp hσ j m := by
  have hstep : ∀ w, toTorus hπ hp hσ j (σ.translateK (v := (Pi.single c (1 : ℝ) : ι → ℝ))
      (hTc c) (hT c) (add_mem_whole _) j w) = toTorus hπ hp hσ j w := fun w => by
    have h := (toTorus_eq_zero_iff hπ hp hT hTc hTπ hσ hinj hj _).2
      (sub_mem_shiftRelations (t := unitShift hT hTc ∅ j) (Finset.mem_univ c) w)
    rw [map_sub, sub_eq_zero, unitShift_of_notMem hT hTc (Finset.notMem_empty c)] at h
    exact h.symm
  obtain ⟨f₁, F₁, hb₁, hf₁, hF₁⟩ := hex m
  obtain ⟨f₂, F₂, hb₂, hf₂, hF₂⟩ := hex (m + Pi.single c 1)
  have huv : (fun i => (m i : ℝ)) + (Pi.single c (1 : ℝ) : ι → ℝ) =
      fun i => (((m + Pi.single c (1 : ℤ) : ι → ℤ) i : ℤ) : ℝ) := funext fun i => by
    rcases eq_or_ne i c with rfl | hi
    · simp
    · simp [hi]
  constructor
  · intro h f F hb hf hF w
    have e := translateK_translateK_whole hπ hf hb (hTc c) (hT c) hf₂ hb₂ huv
      (by rw [← Function.comp_assoc, hTπ, hF, hF₂]) j w
    have h2 := h f₂ F₂ hb₂ hf₂ hF₂ w
    rw [← e, hstep] at h2
    exact h2
  · intro h f F hb hf hF w
    have e := translateK_translateK_whole hπ hf₁ hb₁ (hTc c) (hT c) hf hb huv
      (by rw [← Function.comp_assoc, hTπ, hF₁, hF]) j w
    rw [← e, hstep]
    exact h f₁ F₁ hb₁ hf₁ hF₁ w

include hT hTc hTπ in
/-- **The image in the torus is invariant under integer translations.** -/
theorem toTorus_translate
    (hinj : ∀ (C : Finset ι) (i : ι) (j : ℕ), i ∉ C → ∀ x,
      x - unitShift hT hTc ∅ j i x ∈ shiftRelations (unitShift hT hTc ∅ j) C →
        x ∈ shiftRelations (unitShift hT hTc ∅ j) C)
    (hex : ∀ m : ι → ℤ, ∃ f F, IsBundleMap σ σ f F ∧
      (∀ x i, (f x).out i = x.out i + (m i : ℝ)) ∧ Fπ ∘ F = Fπ)
    {j : ℕ} (hj : Fintype.card ι ≤ j) (m : ι → ℤ)
    {f : WithTrivialAction G (ι → ℝ) → WithTrivialAction G (ι → ℝ)} {F : Q → Q}
    (hb : IsBundleMap σ σ f F) (hf : ∀ x i, (f x).out i = x.out i + (m i : ℝ))
    (hF : Fπ ∘ F = Fπ) (w : σ.PartK (coordBox (axisBox (∅ : Finset ι) univ)) j) :
    toTorus hπ hp hσ j
      (σ.translateK (v := fun i => (m i : ℝ)) hf hb (add_mem_whole fun i => (m i : ℝ)) j w) =
        toTorus hπ hp hσ j w := by
  suffices key : ∀ m, Invariant hπ hp hσ j m from key m f F hb hf hF w
  have h0 : Invariant hπ hp hσ j (0 : ι → ℤ) := fun f F hb hf hF w => by
    have hfid : f = id := funext fun x => funext fun i => (hf x i).trans (by simp; rfl)
    subst hfid
    have hFid : F = id := hb.eq_of_comp_eq σ.isBundleMap_id hπ hF
    subst hFid
    exact congrArg _ (pushK_id (isOpenEmbedding_translation hf (add_mem_whole _)) j w)
  have hline : ∀ (c : ι) (n : ℤ) (m : ι → ℤ), Invariant hπ hp hσ j m →
      Invariant hπ hp hσ j (m + Pi.single c n) := by
    intro c n
    induction n using Int.induction_on with
    | zero => intro m hm; simpa using hm
    | succ n ih =>
      intro m hm
      rw [Pi.single_add, ← add_assoc,
        invariant_add_single_iff hπ hp hT hTc hTπ hσ hinj hex hj c]
      exact ih m hm
    | pred n ih =>
      intro m hm
      rw [← invariant_add_single_iff hπ hp hT hTc hTπ hσ hinj hex hj c, add_assoc,
        ← Pi.single_add, sub_add_cancel]
      exact ih m hm
  intro m
  suffices key : ∀ s : Finset ι, Invariant hπ hp hσ j (∑ c ∈ s, Pi.single c (m c)) by
    simpa [Finset.univ_sum_single] using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert c s hc ih =>
    rw [Finset.sum_insert hc, add_comm]
    exact hline c _ _ ih

include hT hTc hTπ in
/-- **On a box inside a translate of the cell the map is the extension along the quotient.** -/
theorem toTorus_boxPush
    (hinj : ∀ (C : Finset ι) (i : ι) (j : ℕ), i ∉ C → ∀ x,
      x - unitShift hT hTc ∅ j i x ∈ shiftRelations (unitShift hT hTc ∅ j) C →
        x ∈ shiftRelations (unitShift hT hTc ∅ j) C)
    (hex : ∀ m : ι → ℤ, ∃ f F, IsBundleMap σ σ f F ∧
      (∀ x i, (f x).out i = x.out i + (m i : ℝ)) ∧ Fπ ∘ F = Fπ)
    {j : ℕ} (hj : Fintype.card ι ≤ j) (m : ι → ℤ) {s : ι → Set ℝ} (hso : ∀ i, IsOpen (s i))
    (hsub : ∀ i, s i ⊆ Ioo (m i : ℝ) (m i + 1))
    (hs : ∀ i, s i ⊆ axisBox (∅ : Finset ι) univ i)
    (hso' : ∀ i, ∃ U, IsOpen U ∧ s i = axisBox (∅ : Finset ι) univ i ∩ U)
    (hm : MapsTo p (coordBox (G := G) s : Set (WithTrivialAction G (ι → ℝ)))
      ((⊤ : SubMulAction G X) : Set X))
    (hmo : IsOpenEmbedding (hm.restrict p _ ((⊤ : SubMulAction G X) : Set X)))
    (x : σ.PartK (coordBox s) j) :
    toTorus hπ hp hσ j (σ.boxPush hs hso' j x) = hπ.pushK hm hmo j x := by
  obtain ⟨f, F, hb, hf, hF⟩ := hex m
  -- the box translated into the cell
  let s₀ : ι → Set ℝ := fun i => (fun r => r + (m i : ℝ)) ⁻¹' s i
  have hiff : ∀ i r, r + (fun i => (m i : ℝ)) i ∈ s i ↔ r ∈ s₀ i := fun _ _ => Iff.rfl
  obtain ⟨y, rfl⟩ := (σ.bijective_translateK (v := fun i => (m i : ℝ)) hf hb hiff j).2 x
  have hsW : ∀ i, s₀ i ⊆ axisBox (∅ : Finset ι) univ i := fun i r _ => by simp [axisBox]
  have hs₀o : ∀ i, IsOpen (s₀ i) := fun i => (hso i).preimage (continuous_add_const _)
  have hsWo : ∀ i, ∃ U, IsOpen U ∧ s₀ i = axisBox (∅ : Finset ι) univ i ∩ U := fun i =>
    ⟨s₀ i, hs₀o i, by simp [axisBox]⟩
  rw [← σ.translateK_boxPush (v := fun i => (m i : ℝ)) hf hb hsW hsWo hs hso' hiff
    (add_mem_whole _) j y, toTorus_translate hπ hp hT hTc hTπ hσ hinj hex hj m hb hf hF]
  have hcell : ∀ i, s₀ i ⊆ axisBox (∅ : Finset ι) (Ioo 0 1) i := fun i r hr => by
    have h := hsub i hr
    simp only [axisBox, Finset.notMem_empty, if_false]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hcello : ∀ i, ∃ U, IsOpen U ∧ s₀ i = axisBox (∅ : Finset ι) (Ioo 0 1) i ∩ U := fun i =>
    ⟨s₀ i, hs₀o i, (inter_eq_right.2 (hcell i)).symm⟩
  set u := σ.boxPush hcell hcello j y with hu
  set z := hπ.pushK (hp.mapsTo_cell ∅) (hp.isOpenEmbedding_cell ∅) j u with hz
  have h1 : σ.boxPush hsW hsWo j y = toSubspace hπ hp ∅ j z := by
    rw [toSubspace, AddMonoidHom.comp_apply, hz, hπ.pullK_pushK, hu,
      σ.boxPush_boxPush _ _ _ _ hsW hsWo]
  rw [h1, toTorus_toSubspace, hz, hu, boxPush, translateK, pushTop]
  have hm₀ : MapsTo p (coordBox (G := G) s₀ : Set (WithTrivialAction G (ι → ℝ)))
      ((⊤ : SubMulAction G X) : Set X) := fun _ _ => trivial
  have o₁ : IsOpenEmbedding (((hp.mapsTo_cell ∅).comp (coordBox_mono hcell)).restrict (p ∘ id)
      (coordBox (G := G) s₀ : Set (WithTrivialAction G (ι → ℝ))) (piece K ∅ ∅ : Set X)) :=
    (hp.isOpenEmbedding_cell ∅).comp (isOpenEmbedding_coordBox hcell hcello)
  have o₂ : IsOpenEmbedding (hm₀.restrict p (coordBox (G := G) s₀ :
      Set (WithTrivialAction G (ι → ℝ))) ((⊤ : SubMulAction G X) : Set X)) :=
    (IsOpenEmbedding.inclusion (fun _ _ => trivial)
      ((isOpen_piece_cell hp).preimage continuous_subtype_val)).comp o₁
  have o₃ := hmo.comp (isOpenEmbedding_translation (v := fun i => (m i : ℝ)) hf hiff)
  have hpf : p ∘ f = p := funext fun x => (hp.eq_iff _ _).2 fun i => ⟨m i, by rw [hf]; ring⟩
  refine Eq.trans ?_ (hπ.pushK_pushK hb hm hmo (mapsTo_translation (v := fun i => (m i : ℝ)) hf
    hiff) (isOpenEmbedding_translation (v := fun i => (m i : ℝ)) hf hiff) o₃ j y).symm
  have t0 : (piece K (∅ : Finset ι) ∅ : Set X) ⊆ (⊤ : SubMulAction G X) := fun _ _ => trivial
  have to0 : IsOpenEmbedding (Set.inclusion t0) :=
    IsOpenEmbedding.inclusion t0 ((isOpen_piece_cell hp).preimage continuous_subtype_val)
  refine (congrArg (τ.isBundleMap_id.pushK t0 to0 j)
    (hπ.pushK_pushK σ.isBundleMap_id (hp.mapsTo_cell ∅) (hp.isOpenEmbedding_cell ∅)
      (coordBox_mono hcell) (isOpenEmbedding_coordBox hcell hcello) o₁ j y)).trans ?_
  refine (τ.isBundleMap_id.pushK_pushK (hπ.comp σ.isBundleMap_id) t0 to0
    ((hp.mapsTo_cell ∅).comp (coordBox_mono hcell)) o₁ o₂ j y).trans ?_
  exact (IsBundleMap.pushK_congr _ hπ rfl rfl _ _ hm₀ o₂ j y).trans
    ((hπ.comp hb).pushK_congr hπ hpf hF _ _ hm₀ o₂ j y).symm

variable [T2Space G]

include hT hTc hTπ in
/-- **On a bounded convex open set on which the quotient is an open embedding the map is the
extension along the quotient.** -/
theorem toTorus_pushK
    (hinj : ∀ (C : Finset ι) (i : ι) (j : ℕ), i ∉ C → ∀ x,
      x - unitShift hT hTc ∅ j i x ∈ shiftRelations (unitShift hT hTc ∅ j) C →
        x ∈ shiftRelations (unitShift hT hTc ∅ j) C)
    (hex : ∀ m : ι → ℤ, ∃ f F, IsBundleMap σ σ f F ∧
      (∀ x i, (f x).out i = x.out i + (m i : ℝ)) ∧ Fπ ∘ F = Fπ)
    {j : ℕ} (hj : Fintype.card ι ≤ j) {U : Set (ι → ℝ)} (hUc : Convex ℝ U) (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUn : U.Nonempty)
    {S : SubMulAction G (WithTrivialAction G (ι → ℝ))} (hS : ∀ x, x ∈ S ↔ x.out ∈ U)
    (hW : (S : Set (WithTrivialAction G (ι → ℝ))) ⊆
      coordBox (G := G) (axisBox (∅ : Finset ι) univ))
    (hWo : IsOpenEmbedding (Set.inclusion hW))
    (hm : MapsTo p (S : Set (WithTrivialAction G (ι → ℝ))) ((⊤ : SubMulAction G X) : Set X))
    (hmo : IsOpenEmbedding (hm.restrict p _ ((⊤ : SubMulAction G X) : Set X)))
    (u : σ.PartK S j) :
    toTorus hπ hp hσ j (σ.isBundleMap_id.pushK hW hWo j u) = hπ.pushK hm hmo j u := by
  -- a small box in `U` off the integers
  obtain ⟨q, hq⟩ := hUn
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hUo q hq
  let e : ℝ := min δ 1 / 2
  have he : 0 < e := half_pos (lt_min hδ one_pos)
  let m : ι → ℤ := fun i => ⌊q i⌋
  let t : ι → Set ℝ := fun i => Ioo (q i) (min (q i + e) (m i + 1))
  have htU : ∀ x : ι → ℝ, (∀ i, x i ∈ t i) → x ∈ U := fun x hx => hδU <| by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    rw [Real.dist_eq, abs_lt]
    have h1 := hx i
    have h2 : x i < q i + e := h1.2.trans_le (min_le_left _ _)
    have h3 : e ≤ δ / 2 := by
      show min δ 1 / 2 ≤ δ / 2
      linarith [min_le_left δ 1]
    exact ⟨by linarith [h1.1], by linarith⟩
  have htn : (Set.univ.pi t).Nonempty := univ_pi_nonempty_iff.2 fun i => nonempty_Ioo.2
    (lt_min (by linarith) (Int.lt_floor_add_one _))
  have hBS : (coordBox (G := G) t : Set (WithTrivialAction G (ι → ℝ))) ⊆ S := fun x hx =>
    (hS x).2 (htU x.out hx)
  have htop : ∀ i, t i ⊆ axisBox (∅ : Finset ι) univ i := fun i r _ => by simp [axisBox]
  have htopo : ∀ i, ∃ V, IsOpen V ∧ t i = axisBox (∅ : Finset ι) univ i ∩ V := fun i =>
    ⟨t i, isOpen_Ioo, by simp [axisBox]⟩
  let c : WithTrivialAction G (ι → ℝ) ≃ₜ (ι → ℝ) := Homeomorph.refl (ι → ℝ)
  have hc : ∀ (g : G) x, c (g • x) = c x := fun _ _ => rfl
  have e₁ : coordPart c hc (Set.univ.pi t) = coordBox (G := G) t :=
    SetLike.ext fun x => by simp [mem_coordPart, mem_coordBox]; rfl
  have e₂ : coordPart c hc U = S := SetLike.ext fun x => ((hS x).trans Iff.rfl).symm
  have hexc := isPushBijective_of_convex (τ := σ) hc (hasCubeExcision σ)
    (convex_pi fun i _ => convex_Ioo _ _) (isOpen_set_pi finite_univ fun i _ => isOpen_Ioo)
    htn hUc hUo hUb fun x hx => htU x fun i => hx i (mem_univ i)
  rw [e₁, e₂] at hexc
  have hBo : IsOpenEmbedding (Set.inclusion hBS) := IsOpenEmbedding.inclusion hBS <| by
    refine IsOpen.preimage continuous_subtype_val ?_
    rw [show (coordBox (G := G) t : Set (WithTrivialAction G (ι → ℝ))) =
        ⋂ i, (fun x : WithTrivialAction G (ι → ℝ) => x.out i) ⁻¹' t i from
      Set.ext fun x => by simp [mem_coordBox]]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_coord i)
  obtain ⟨b, rfl⟩ := (hexc j hBS hBo).2 u
  rw [σ.isBundleMap_id.pushK_pushK σ.isBundleMap_id hW hWo hBS hBo
      (hWo.comp hBo) j b,
    hπ.pushK_pushK σ.isBundleMap_id hm hmo hBS hBo (hmo.comp hBo) j b]
  exact toTorus_boxPush hπ hp hT hTc hTπ hσ hinj hex hj m (fun i => isOpen_Ioo)
    (fun i r hr => ⟨lt_of_le_of_lt (Int.floor_le _) hr.1, hr.2.trans_le (min_le_right _ _)⟩)
    htop htopo (hm.comp hBS) (hmo.comp hBo) b

end KTheory.CompactOperatorBundle
