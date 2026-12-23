/-
Signs of borders of linear maps which are realised by operators between Banach spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BorderSign
import Canon.Lemmas.FurtherProofs.SingularSigns.Extension

/-!
# Signs of borders

Let an operator between Banach spaces realise a linear map on a space of good sections.  A border of
the map, of admitted vectors and forms, extends the operator by finitely many unknowns and
equations.  The border frames the map exactly if the extension is invertible.  The relative sign of
two framings is that of their extensions.  So a choice of signs of invertible extensions, over a
class of operators which differ by limits of operators of finite rank, computes relative and
transported signs.

## Main results

* `FloerAnalysis.Orientation.Realisation.HasSign.relSign_eq`: relative signs are products of signs.
* `FloerAnalysis.Orientation.Realisation.transportSign_iff_of_hasSign`: so are transported signs.
-/

open Set SingularInstanton
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.InstantonKnot (BorderFunction Orients IsOperatorClass)

noncomputable section

/-- The operators of a class are Fredholm operators. -/
theorem FurtherProofs.InstantonKnot.IsOperatorClass.isFredholm {W E : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {𝒟 : Set (W →L[ℝ] E)} (h : IsOperatorClass 𝒟)
    {L : W →L[ℝ] E} (hL : L ∈ 𝒟) : IsFredholm L := by
  obtain ⟨p, q, S, hS, hi⟩ := h.exists_isInvertible
  have h1 := (FloerAnalysis.isFredholm_add_compact (PropertyP.isFredholm_of_prod hi).1
    (PropertyP.isCompactOperator_of_mem_approximable (h.sub_mem hS hL))).1
  exact (add_sub_cancel _ L) ▸ h1

/-- Let borders have signs `P t g c` over the maps of a family, constant while they frame the maps,
so that relative signs are products.  Then the transported sign is the product of the signs. -/
theorem SingularInstanton.TransportSign.eq_mul {U T : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup T] [Module ℝ T] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    {D : ℝ → U → T} {f g : Border U T} {s s₀ s₁ : ℤ} (hs : TransportSign D U0 T0 Q0 f g s)
    {P : ℝ → Border U T → ℤ → Prop} (hP : ∀ t ∈ Icc (0 : ℝ) 1, ∀ f g a b,
      P t f a → P t g b → relSign (D t) U0 T0 Q0 f g = a * b)
    (hc : ∀ a b, Icc a b ⊆ Icc 0 1 → ∀ g : Border U T,
      (∀ t ∈ Icc a b, g.IsFraming (D t) U0 T0 Q0) → ∃ c, ∀ t ∈ Icc a b, P t g c)
    (hf : P 0 f s₀) (hg : P 1 g s₁) : s = s₀ * s₁ := by
  obtain ⟨hD, N, r, k, h0, h1, hm, hfr, -, rfl⟩ := hs
  have hr := mem_Icc_of_subdivision h0 h1 hm
  have hleft : ∀ i : Fin (N + 1), r i.castSucc ∈ Icc (r i.castSucc) (r i.succ) := fun i =>
    left_mem_Icc.2 (hm.monotone Fin.castSucc_lt_succ.le)
  have hright : ∀ i : Fin (N + 1), r i.succ ∈ Icc (r i.castSucc) (r i.succ) := fun i =>
    right_mem_Icc.2 (hm.monotone Fin.castSucc_lt_succ.le)
  choose c hc using fun i : Fin (N + 1) =>
    hc _ _ (Icc_subset_Icc (hr i.castSucc).1 (hr i.succ).2) (k i) (hfr i)
  have e0 : relSign (D 0) U0 T0 Q0 f (k 0) = s₀ * c 0 := by
    have h2 : (0 : ℝ) ∈ Icc (r (Fin.castSucc 0)) (r (Fin.succ 0)) := by
      rw [← h0]
      exact hleft 0
    exact hP 0 ⟨le_rfl, zero_le_one⟩ _ _ _ _ hf (hc 0 0 h2)
  have e1 : relSign (D 1) U0 T0 Q0 (k (Fin.last N)) g = c (Fin.last N) * s₁ := by
    have h2 : (1 : ℝ) ∈ Icc (r (Fin.last N).castSucc) (r (Fin.last N).succ) := by
      rw [← h1]
      exact hright (Fin.last N)
    exact hP 1 ⟨zero_le_one, le_rfl⟩ _ _ _ _ (hc _ 1 h2) hg
  have e2 : ∀ i : Fin N, relSign (D (r i.succ.castSucc)) U0 T0 Q0 (k i.castSucc) (k i.succ) =
      c i.castSucc * c i.succ := fun i => by
    have h2 : r i.succ.castSucc ∈ Icc (r i.castSucc.castSucc) (r i.castSucc.succ) := by
      rw [← Fin.succ_castSucc]
      exact hright _
    exact hP _ (hr _) _ _ _ _ (hc _ _ h2) (hc _ _ (hleft _))
  have e3 : (∏ i, c i) * ∏ i, c i = 1 := by
    rw [← Finset.prod_mul_distrib, Finset.prod_eq_one fun i _ => ?_]
    obtain ⟨V, hV, hV'⟩ := (hD _ (hr i.castSucc)).1
    rw [← hP _ (hr _) _ _ _ _ (hc i _ (hleft i)) (hc i _ (hleft i))]
    exact relSign_self (hfr i _ (hleft i)) U0.zero_mem T0.zero_mem hV'.map_zero
  rw [e0, e1, Finset.prod_congr rfl fun i _ => e2 i, Finset.prod_mul_distrib]
  nth_rw 1 [Fin.prod_univ_succ] at e3
  rw [Fin.prod_univ_castSucc] at e3
  linear_combination (s₀ * s₁) * e3

namespace FloerAnalysis.Orientation.Realisation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} (R : Realisation U0 T0 Q0 W E)

variable {R} {D : U → T} {L : W →L[ℝ] E} {f g b : Border U T}
  {S : W × (Fin b.m → ℝ) →L[ℝ] E × (Fin b.n → ℝ)} {σ : BorderFunction W E} {s s₀ s₁ : ℤ}
  {𝒟 : Set (W →L[ℝ] E)}

/-- Bounded forms give extensions. -/
theorem isExtension_bordered (hψ : ∀ j, b.ψ j ∈ T0) {ℓ : Fin b.n → W →L[ℝ] ℝ}
    (hℓ : ∀ i, ∀ u : U0, b.Q u i = ℓ i (R.emb u)) (L : W →L[ℝ] E) :
    R.IsExtension L b (bordered L (fun j => R.tgt ⟨b.ψ j, hψ j⟩) ℓ b.M) := by
  refine ⟨hψ, fun x p => ?_, fun u p => ?_⟩
  · rw [bordered_apply]
  · rw [bordered_apply]
    exact congrArg (· + b.M.mulVec p) (funext fun i => (hℓ i u).symm)

/-- Borders of admitted vectors and forms have extensions. -/
theorem exists_isExtension (hψ : ∀ j, b.ψ j ∈ T0) (hQ : ∀ i, (fun u => b.Q u i) ∈ Q0)
    (L : W →L[ℝ] E) : ∃ S, R.IsExtension L b S := by
  obtain ⟨ℓ, hℓ⟩ := R.exists_borderForms hQ
  exact ⟨_, isExtension_bordered hψ hℓ L⟩

/-- Extensions are given by bounded forms. -/
theorem IsExtension.exists_eq_bordered (h : R.IsExtension L b S) :
    ∃ ℓ : Fin b.n → W →L[ℝ] ℝ, (∀ i, ∀ u : U0, b.Q u i = ℓ i (R.emb u)) ∧
      S = bordered L (fun j => R.tgt ⟨b.ψ j, h.mem j⟩) ℓ b.M := by
  have h0 : b.Q 0 = 0 := by
    have h1 := h.snd_eq 0 0
    rw [map_zero, Prod.mk_zero_zero, map_zero, Matrix.mulVec_zero, add_zero] at h1
    exact h1.symm
  refine ⟨fun i => .proj i ∘L .snd ℝ E _ ∘L S ∘L .inl ℝ W _, fun i u => ?_,
    ContinuousLinearMap.ext fun x => ?_⟩
  · have h1 := h.snd_eq u 0
    rw [Matrix.mulVec_zero, add_zero] at h1
    exact (congrFun h1 i).symm
  · have h1 := h.snd_eq 0 x.2
    rw [map_zero, Submodule.coe_zero, h0, zero_add] at h1
    rw [bordered_apply]
    refine Prod.ext (h.fst_eq x.1 x.2) ?_
    rw [← h1]
    change (S x).2 = (S (x.1, 0)).2 + (S (0, x.2)).2
    rw [← Prod.snd_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

open FurtherProofs.InstantonKnot in
theorem IsExtension.corner_eq (h : R.IsExtension L b S) : corner S = L :=
  ContinuousLinearMap.ext fun x => by
    rw [corner_apply, h.fst_eq]
    simp

/-- The extended equations on good sections. -/
theorem IsExtension.apply_eq (h : R.IsExtension L b S) (hD : R.Realises D L) {u : U0}
    {p : Fin b.m → ℝ} {f : T0} {y : Fin b.n → ℝ}
    (hu : Border.extend D b.ψ b.Q b.M ((u : U), p) = ((f : T), y)) :
    S (R.emb u, p) = (R.tgt f, y) := by
  refine Prod.ext ?_ ((h.snd_eq u p).trans (congrArg Prod.snd hu))
  rw [h.fst_eq, hD.comm]
  simp only [← map_smul, ← map_sum, ← map_add]
  exact congrArg R.tgt (Subtype.ext (by simpa [Border.extend] using (congrArg Prod.fst hu :)))

section Complete

variable [CompleteSpace W] [CompleteSpace E]

/-- A border is a framing if its extension is invertible. -/
theorem IsExtension.isFraming (h : R.IsExtension L b S) (hS : S.IsInvertible) (hD : R.Realises D L)
    (hQ : ∀ i, (fun u => b.Q u i) ∈ Q0) : b.IsFraming D U0 T0 Q0 := by
  obtain ⟨ℓ, hℓ, h1⟩ := h.exists_eq_bordered
  have hL := (FurtherProofs.PropertyP.isFredholm_of_prod hS).1
  rw [← FurtherProofs.InstantonKnot.corner, h.corner_eq] at hL
  exact (R.isFraming_iff hD hL b h.mem hQ ℓ hℓ).2 (h1 ▸ hS.bijective)

/-- The extensions by a framing are invertible. -/
theorem IsExtension.isInvertible (h : R.IsExtension L b S) (hD : R.Realises D L)
    (hL : IsFredholm L) (hb : b.IsFraming D U0 T0 Q0) : S.IsInvertible := by
  obtain ⟨ℓ, hℓ, h1⟩ := h.exists_eq_bordered
  have h2 := (R.isFraming_iff hD hL b h.mem hb.2.1 ℓ hℓ).1 hb
  rw [← h1] at h2
  exact ⟨.ofBijective S (LinearMap.ker_eq_bot.2 h2.1) (LinearMap.range_eq_top.2 h2.2),
    ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

end Complete

section Sign

open Module FurtherProofs.PropertyP
open SingularInstanton.Border (IsUniquelySolvable compMatrix extend solve)

variable {μ ν : ℕ} {ψ ψ' : Fin μ → T} {Q Q' : U → Fin ν → ℝ} {M M' : Matrix (Fin ν) (Fin μ) ℝ}
  {S S' : W × (Fin μ → ℝ) →L[ℝ] E × (Fin ν → ℝ)}

/-- The determinant that compares two borders of one level has the relative sign of the
extensions. -/
theorem sign_det_compMatrix (hD : R.Realises D L) (h : R.IsExtension L ⟨μ, ν, ψ, Q, M⟩ S)
    (h' : R.IsExtension L ⟨μ, ν, ψ', Q', M'⟩ S') (hS : S.IsInvertible) (hS' : S'.IsInvertible)
    (hb : IsUniquelySolvable D U0 T0 ψ' Q' M') :
    (SignType.sign (compMatrix D U0 ψ ψ' Q Q' M M').det : ℤ) =
      FurtherProofs.PropertyP.relSign S' S := by
  let A : W × (Fin μ → ℝ) →ₗ[ℝ] (Fin μ → ℝ) × (Fin ν → ℝ) :=
    (LinearMap.snd ℝ W (Fin μ → ℝ)).prod (LinearMap.snd ℝ E (Fin ν → ℝ) ∘ₗ (S - S').toLinearMap)
  let B : (Fin μ → ℝ) × (Fin ν → ℝ) →ₗ[ℝ] E × (Fin ν → ℝ) :=
    (LinearMap.fst ℝ E (Fin ν → ℝ) ∘ₗ (S - S').toLinearMap ∘ₗ LinearMap.inr ℝ W (Fin μ → ℝ)).prodMap
      LinearMap.id
  let C : (Fin μ → ℝ) × (Fin ν → ℝ) →ₗ[ℝ] W × (Fin μ → ℝ) := S'.inverse.toLinearMap ∘ₗ B
  have hB : ∀ p y, B (p, y) = (∑ j, p j • (R.tgt ⟨ψ j, h.mem j⟩ - R.tgt ⟨ψ' j, h'.mem j⟩), y) :=
    fun p y => Prod.ext ((congrArg₂ (· - ·) (h.fst_eq 0 p) (h'.fst_eq 0 p)).trans (by
      simp only [map_zero, zero_add, smul_sub, Finset.sum_sub_distrib]
      rfl)) rfl
  have hCA : (S'.inverse ∘L (S - S')).toLinearMap = C ∘ₗ A := LinearMap.ext fun x =>
    congrArg S'.inverse (Prod.ext ((congrArg₂ (· - ·) (h.fst_eq x.1 x.2) (h'.fst_eq x.1 x.2)).trans
      (by
        refine Eq.trans ?_ (congrArg Prod.fst (hB x.2 _)).symm
        simp only [add_sub_add_left_eq_sub, smul_sub, Finset.sum_sub_distrib]
        rfl)) rfl)
  have hr : S'.inverse ∘L (S - S') ∈ finiteRank (W × (Fin μ → ℝ)) (W × (Fin μ → ℝ)) := by
    rw [mem_finiteRank_iff, hCA]
    exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range A C)
  rw [FurtherProofs.PropertyP.relSign, signOneAdd_of_finiteRank hr
      (isInvertible_id_add hS' hS), hCA, detOneAdd_comp,
    ← LinearMap.det_toMatrix ((Pi.basisFun ℝ (Fin μ)).prod (Pi.basisFun ℝ (Fin ν)))]
  congr 3
  ext l k
  obtain ⟨f, y, hcol, hBk⟩ : ∃ (f : T0) (y : Fin ν → ℝ),
      Sum.elim (fun j => (ψ j - ψ' j, (0 : Fin ν → ℝ)))
        (fun i => ((0 : T), Pi.single i (1 : ℝ))) k = ((f : T), y) ∧
      B (((Pi.basisFun ℝ (Fin μ)).prod (Pi.basisFun ℝ (Fin ν))) k) = (R.tgt f, y) := by
    rcases k with j | i
    · refine ⟨⟨ψ j, h.mem j⟩ - ⟨ψ' j, h'.mem j⟩, 0, rfl, ?_⟩
      simp [hB, Pi.single_apply]
    · refine ⟨0, Pi.single i 1, rfl, ?_⟩
      simp [hB]
  obtain ⟨⟨u, p⟩, ⟨hu, hup⟩, -⟩ := hb.existsUnique f f.2 y
  have hz : C (((Pi.basisFun ℝ (Fin μ)).prod (Pi.basisFun ℝ (Fin ν))) k) =
      (R.emb ⟨u, hu⟩, p) := by
    refine hS'.injective ((hS'.self_apply_inverse _).trans (hBk.trans ?_))
    exact (h'.apply_eq hD (u := ⟨u, hu⟩) (f := f) hup).symm
  have hA : A (R.emb ⟨u, hu⟩, p) = (p, Q u - Q' u + (M - M').mulVec p) := Prod.ext rfl
    ((congrArg₂ (· - ·) (h.snd_eq ⟨u, hu⟩ p) (h'.snd_eq ⟨u, hu⟩ p)).trans (by
      rw [Matrix.sub_mulVec, ← add_sub_add_comm]
      rfl))
  rw [compMatrix, Matrix.of_apply, hcol,
    SingularInstanton.Border.solve_eq (hb.existsUnique f f.2 y) ⟨hu, hup⟩,
    LinearMap.toMatrix_apply, LinearMap.add_apply, LinearMap.comp_apply, hz, hA,
    LinearMap.id_apply, map_add, Finsupp.add_apply, Basis.repr_self, Matrix.one_apply,
    Finsupp.single_apply]
  rcases l with l | l <;> simp [eq_comm]

end Sign

open FurtherProofs.InstantonKnot in
/-- Extensions of borders brought to a higher level. -/
theorem IsExtension.level (h : R.IsExtension L b S) (r : ℕ) :
    R.IsExtension L ⟨b.m + r, b.n + r, b.padψ (b.m + r), b.padQ (b.n + r),
      b.padM (b.m + r) (b.n + r)⟩ (level S r) := by
  have hmem : ∀ j, b.padψ (b.m + r) j ∈ T0 := Fin.addCases
    (fun j => by rw [Border.padψ_castAdd]; exact h.mem j)
    fun j => by rw [Border.padψ_natAdd]; exact T0.zero_mem
  refine ⟨hmem, fun x p => ?_, fun u p => ?_⟩
  · have h1 : ∀ j : Fin r, p (Fin.natAdd b.m j) • R.tgt ⟨_, hmem (Fin.natAdd b.m j)⟩ = 0 :=
      fun j => by
        rw [show (⟨_, hmem (Fin.natAdd b.m j)⟩ : T0) = 0 from Subtype.ext (Border.padψ_natAdd ..),
          map_zero, smul_zero]
    rw [level_apply, h.fst_eq]
    refine congrArg (L x + ·) (Eq.trans ?_ (Fin.sum_univ_add _).symm)
    refine Eq.trans ?_ (congrArg _ (Finset.sum_eq_zero fun j _ => h1 j)).symm
    rw [add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (fun v : T0 => p (Fin.castAdd r j) • R.tgt v)
      (Subtype.ext (Border.padψ_castAdd ..)).symm
  · rw [level_apply, h.snd_eq]
    exact (congrArg Prod.snd (Border.extend_pad (fun _ => (0 : T)) b r (u : U) p)).symm

/-- Operators with the same corner differ by one of finite rank. -/
private theorem sub_mem_of_corner_eq {p q : ℕ} {S S' : W × (Fin p → ℝ) →L[ℝ] E × (Fin q → ℝ)}
    (h : FurtherProofs.InstantonKnot.corner S' = FurtherProofs.InstantonKnot.corner S) :
    S' - S ∈ FurtherProofs.PropertyP.approximable _ _ := by
  open FurtherProofs.PropertyP in
  refine mem_approximable_prod (mem_approximable_coprod ?_
    (mem_approximable_of_finiteDimensional _ (.inl inferInstance)))
      (mem_approximable_of_finiteDimensional _ (.inr inferInstance))
  convert zero_mem (approximable W E) using 1
  refine ContinuousLinearMap.ext fun x => ?_
  exact sub_eq_zero.2 (DFunLike.congr_fun h x)

section Complete

variable [CompleteSpace W] [CompleteSpace E]

open FurtherProofs.InstantonKnot in
/-- **The relative sign of two framings** is that of their extensions. -/
theorem IsExtension.relSign_eq {S : W × (Fin f.m → ℝ) →L[ℝ] E × (Fin f.n → ℝ)}
    {S' : W × (Fin g.m → ℝ) →L[ℝ] E × (Fin g.n → ℝ)} (hf : R.IsExtension L f S)
    (hg : R.IsExtension L g S') (hS : S.IsInvertible) (hS' : S'.IsInvertible)
    (hD : R.Realises D L) (hfQ : ∀ i, (fun u => f.Q u i) ∈ Q0)
    (hgQ : ∀ i, (fun u => g.Q u i) ∈ Q0) : relSign D U0 T0 Q0 f g = sign S S' := by
  have h1 := hf.isFraming hS hD hfQ
  have h2 := hg.isFraming hS' hD hgQ
  have hidx := h1.index_eq hD.isLinearMap h2
  have hlevel : ∀ {b : Border U T} {A : W × (Fin b.m → ℝ) →L[ℝ] E × (Fin b.n → ℝ)}
      (_ : R.IsExtension L b A) (_ : A.IsInvertible) {μ ν r : ℕ} (_ : μ = b.m + r)
      (_ : ν = b.n + r), ∃ A' : W × (Fin μ → ℝ) →L[ℝ] E × (Fin ν → ℝ),
        R.IsExtension L ⟨μ, ν, b.padψ μ, b.padQ ν, b.padM μ ν⟩ A' ∧ A'.IsInvertible ∧
          padded A' = padded A := by
    rintro b A hA hi _ _ r rfl rfl
    exact ⟨_, hA.level r, isInvertible_level hi r, padded_level A r⟩
  obtain ⟨A, hA, iA, e1⟩ := hlevel hf hS (r := g.m) rfl rfl
  obtain ⟨A', hA', iA', e2⟩ := hlevel hg hS' (r := f.m) (add_comm f.m g.m) hidx
  have h3 := sub_mem_of_corner_eq (hA'.corner_eq.trans hA.corner_eq.symm)
  rw [SingularInstanton.relSign_eq hD.isLinearMap h1 h2 (a := g.m) (b := f.m) rfl rfl
      (add_comm f.m g.m) hidx, sign_det_compMatrix hD hA hA' iA iA'
      (h2.isUniquelySolvable_pad f.m (add_comm f.m g.m) hidx),
    FurtherProofs.PropertyP.relSign_comm iA' iA (by simpa using neg_mem h3),
    ← sign_eq_relSign iA iA' h3, sign, e1, e2, ← sign]

/-- **The relative sign of two framings** is the product of their signs. -/
theorem HasSign.relSign_eq (hf : R.HasSign L σ f s₀) (hg : R.HasSign L σ g s₁)
    (hD : R.Realises D L) (hσ : Orients 𝒟 σ) (hL : L ∈ 𝒟)
    (hfQ : ∀ i, (fun u => f.Q u i) ∈ Q0) (hgQ : ∀ i, (fun u => g.Q u i) ∈ Q0) :
    relSign D U0 T0 Q0 f g = s₀ * s₁ := by
  obtain ⟨S, h, hS, rfl⟩ := hf
  obtain ⟨S', h', hS', rfl⟩ := hg
  rw [h.relSign_eq h' hS hS' hD hfQ hgQ,
    hσ.mul_eq_sign (h.corner_eq ▸ hL) (h'.corner_eq ▸ hL) hS hS']

open FurtherProofs.InstantonKnot in
/-- The sign of a border is constant while it frames the maps of a continuous family. -/
private theorem exists_hasSign {D : ℝ → U → T} {L : ℝ → W →L[ℝ] E} {a b : ℝ}
    (hD : ∀ t ∈ Icc a b, R.Realises (D t) (L t)) (hc : ContinuousOn L (Icc a b))
    (h𝒟 : IsOperatorClass 𝒟) (hσ : Orients 𝒟 σ) (hL : ∀ t ∈ Icc a b, L t ∈ 𝒟)
    (hg : ∀ t ∈ Icc a b, g.IsFraming (D t) U0 T0 Q0) :
    ∃ c, ∀ t ∈ Icc a b, R.HasSign (L t) σ g c := by
  rcases lt_or_ge b a with hab | hab
  · exact ⟨0, fun t ht => (hab.not_ge (ht.1.trans ht.2)).elim⟩
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  obtain ⟨ℓ, hℓ⟩ := R.exists_borderForms (hg a ha).2.1
  let e : Fin g.m → E := fun j => R.tgt ⟨g.ψ j, (hg a ha).1 j⟩
  have h1 : ∀ t, R.IsExtension (L t) g (bordered (L t) e ℓ g.M) := fun t =>
    isExtension_bordered (hg a ha).1 hℓ (L t)
  have h2 := fun t ht => (h1 t).isInvertible (hD t ht) (h𝒟.isFredholm (hL t ht)) (hg t ht)
  have h3 : ∀ t ∈ Icc a b, corner (bordered (L t) e ℓ g.M) ∈ 𝒟 := fun t ht =>
    (h1 t).corner_eq.symm ▸ hL t ht
  refine ⟨σ (bordered (L a) e ℓ g.M), fun t ht => ⟨_, h1 t, h2 t ht, ?_⟩⟩
  have h4 : ∀ r ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a t r ∈ Icc a b := fun r hr =>
    (convex_Icc a b).lineMap_mem ha ht hr
  have h5 := FurtherProofs.PropertyP.relSign_eq_one_of_path
    (T := fun r => padded (bordered (L (AffineMap.lineMap a t r)) e ℓ g.M))
    (continuous_padded.comp_continuousOn ((continuous_bordered e ℓ g.M).comp_continuousOn
      (hc.comp AffineMap.lineMap_continuous.continuousOn h4)))
    (fun r hr => isInvertible_padded (h2 _ (h4 r hr))) fun r hr =>
      padded_sub_padded_mem (h2 _ (h4 0 ⟨le_rfl, zero_le_one⟩)) (h2 _ (h4 r hr))
        (h𝒟.sub_mem (h3 _ (h4 0 ⟨le_rfl, zero_le_one⟩)) (h3 _ (h4 r hr)))
  rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at h5
  rw [hσ.eq_mul_sign (h3 a ha) (h3 t ht) (h2 a ha) (h2 t ht), sign, h5, mul_one]

/-- **Transport** along a family of operators in one class compares the signs of two framings. -/
theorem transportSign_iff_of_hasSign {D : ℝ → U → T} {L : ℝ → W →L[ℝ] E}
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, R.Realises (D t) (L t)) (hc : ContinuousOn L (Icc 0 1))
    (h𝒟 : IsOperatorClass 𝒟) (hσ : Orients 𝒟 σ) (hL : ∀ t ∈ Icc (0 : ℝ) 1, L t ∈ 𝒟)
    (hf : R.HasSign (L 0) σ f s₀) (hg : R.HasSign (L 1) σ g s₁)
    (hfQ : ∀ i, (fun u => f.Q u i) ∈ Q0) (hgQ : ∀ i, (fun u => g.Q u i) ∈ Q0) :
    TransportSign D U0 T0 Q0 f g s ↔ s = s₀ * s₁ := by
  have key : ∀ s, TransportSign D U0 T0 Q0 f g s → s = s₀ * s₁ := fun s hs =>
    hs.eq_mul (P := fun t g c => (∀ i, (fun u => g.Q u i) ∈ Q0) ∧ R.HasSign (L t) σ g c)
      (fun t ht f g a b h h' => h.2.relSign_eq h'.2 (hD t ht) hσ (hL t ht) h.1 h'.1)
      (fun a b hab g hg => by
        obtain ⟨c, h⟩ := exists_hasSign (fun t ht => hD t (hab ht)) (hc.mono hab) h𝒟 hσ
          (fun t ht => hL t (hab ht)) hg
        exact ⟨c, fun t ht => ⟨(hg t ht).2.1, h t ht⟩⟩) ⟨hfQ, hf⟩ ⟨hgQ, hg⟩
  refine ⟨key s, ?_⟩
  rintro rfl
  obtain ⟨s, hs⟩ := R.exists_transportSign hD (fun t ht => h𝒟.isFredholm (hL t ht)) hc f g
  exact key s hs ▸ hs

end Complete

end FloerAnalysis.Orientation.Realisation
