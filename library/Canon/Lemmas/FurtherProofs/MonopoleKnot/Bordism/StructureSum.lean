/-
The monopoles on a composite of bordisms for all spin-c structures which are composed of given ones.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Homology
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.IsMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.TwistedModels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.TwistedUnions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.TwistedSystems

/-!
# Sums over spin-c structures

Let a bordism be the composite of two others, or let two ends of a bordism be joined, with spin-c
structures on the parts.  The structures which are composed of them are the unions of the first one
with twists of the second one.  Two monopoles of dimension zero on the parts, with limits of the
same classes on the necks, are matched for exactly one of these structures.  So there are finitely
many structures with matched pairs, and the sum of the numbers of matched pairs over these
structures is that of the products of the numbers of monopoles on the parts.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.IsComposite.exists_hasPairSums`,
  `FurtherProofs.MonopoleKnot.Bordism.IsClosure.exists_hasPairSums`: **the sums over all
  structures**.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism

open InstantonKnot

variable {l m n : ℕ} {Y : Fin l → FramedSlice} {Y' : Fin m → FramedSlice}
  {Y'' : Fin n → FramedSlice} {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}
  {N'' : ∀ i, (Y'' i).FloerData}

section Composite

variable {X : Bordism Y Y''} {L : Bordism Y Y'} {R : Bordism Y' Y''}
  {j : OpenPartialHomeomorph L.Space X.Space} {j' : OpenPartialHomeomorph R.Space X.Space}

/-- **The sum over the structures on a composite.** -/
theorem IsComposite.exists_hasPairSums (h : X.IsComposite L R j j') {M₁ : L.Model N N'}
    {M₂ : R.Model N' N''} {P₁ : M₁.bundle.Family Unit} {P₂ : M₂.bundle.Family Unit}
    (h₁ : P₁.IsRegularOver M₁.ends.swap (fun _ _ => ()) univ 0)
    (h₂ : P₂.IsRegularOver M₂.ends (fun _ _ => ()) univ 0) (hP₂ : P₂.IsOver M₂.ends)
    (hm : P₂.metric () = 1) (he : ∀ m, ∃ k, P₂.neckTerm m = M₂.ends.endTerm k) {σ σ'}
    (hσ : ∀ x u, (P₁.problem fun _ _ => ()).IsCounted
      {z | z.2 ∈ withLimits M₁.ends.swap.toEnd (Sum.rec u x) ∧ z.1 ∈ univ} (σ x u))
    (hσ' : ∀ y u, (P₂.problem fun _ _ => ()).IsCounted
      {z | z.2 ∈ withLimits M₂.ends.toEnd (Sum.rec u y) ∧ z.1 ∈ univ} (σ' y u)) :
    ∃ (k : ℕ) (S : Fin k → X.Structure N N'') (t : Fin k → M₂.Twist P₂),
      (∀ a, (S a).bundle.IsUnionOf M₁.bundle (t a).model.bundle j j') ∧
      (Pairwise fun a b => ¬(S a).IsEquiv (S b)) ∧
      (∀ S' : X.Structure N N'', S'.IsComposedOf M₁.toStructure M₂.toStructure j j' →
        (∀ a, ¬S'.IsEquiv (S a)) → ∃ t' : M₂.Twist P₂,
          S'.bundle.IsUnionOf M₁.bundle t'.model.bundle j j' ∧
          ∀ x y w, ¬IsZeroPair M₁.ends.swap t'.model.ends (P₁.problem fun _ _ => ())
            (t'.family.problem fun _ _ => ()) univ univ x y w) ∧
      HasPairSums M₁.ends.swap M₂.ends P₁ P₂ σ σ' (fun a => (t a).model.ends)
        (fun a => (t a).transport) fun a => (t a).family := by
  let ι := {p : X.Structure N N'' × M₂.Twist P₂ //
    p.1.bundle.IsUnionOf M₁.bundle p.2.model.bundle j j'}
  have hη (v : ∀ k, (Y' k).Slice → ℂ) (hv : ∀ k, v k ∈ gaugeGroup (Y' k).Slice) :
      ∃ i : ι, ∀ k y, (i.1.2.phase (.inl k) y : ℂ) = v k y := by
    obtain ⟨M₂', f, hf, hi, ho⟩ := M₂.exists_isIso (v := fun k y => (v k y)⁻¹) (v' := fun _ _ => 1)
      (fun k => inv_mem_gaugeGroup (hv k)) fun k => ⟨contMDiff_const, fun _ => norm_one⟩
    obtain ⟨t, rfl, ht, -⟩ := Model.exists_twist hP₂ hm he hf hi ho
    obtain ⟨S, hS⟩ := h.exists_isUnionOf M₁ t.model
    exact ⟨⟨(S, t), hS⟩, fun k y => (ht k y).trans (inv_inv _)⟩
  obtain ⟨q, hq⟩ := h.exists_hasNecks
  obtain ⟨k, i, h1, h2, h3⟩ := MonopoleKnot.exists_hasPairSums (W := M₁.ends.swap) (W' := M₂.ends)
    h₁ h₂ hσ hσ' (fun i : ι => i.1.2.isFlat) (fun i => i.1.2.carries)
    ((⟨_, Structure.isEquiv_equivalence⟩ : Setoid (X.Structure N N'')).comap fun i : ι => i.1.1) hη
    fun i i' c c' a b hab => by
      obtain ⟨f, hf, hfv⟩ := i.1.2.exists_isIso
      obtain ⟨f', hf', hfv'⟩ := i'.1.2.exists_isIso
      exact hq.isMatchedBy_iff (S₁ := M₁.toSpincStructure) (S₂ := M₂.toSpincStructure)
        (S₂' := i.1.2.model.toSpincStructure) (S₂'' := i'.1.2.model.toSpincStructure)
        (W₁ := M₁.ends.swap) (W₂ := M₂.ends) (W₂' := i.1.2.model.ends)
        (W₂'' := i'.1.2.model.ends) (S := i.1.1.toSpincStructure) (S' := i'.1.1.toSpincStructure)
        (v := fun k y => i.1.2.phase k y) (v' := fun k y => i'.1.2.phase k y)
        (fun k p hp => M₁.map_outgoing k p (hp.trans_eq (one_mul _)))
        (fun k p hp => M₂.map_incoming k p (neg_pos.1 (hp.trans_eq (neg_one_mul p.1))))
        (i.1.2.model.ends_map_eq M₂) (i'.1.2.model.ends_map_eq M₂) hf hf' hfv hfv'
        (fun k => i.1.2.isFlat.mem_gaugeGroup (.inl k))
        (fun k => i'.1.2.isFlat.mem_gaugeGroup (.inl k)) i.2 i'.2 hab
  refine ⟨k, fun a => (i a).1.1, fun a => (i a).1.2, fun a => (i a).2, h1, fun S' hS hne => ?_, h3⟩
  obtain ⟨M₂', f, v, hv, hf, hi, ho, hU⟩ := h.exists_model hS
  obtain ⟨t, rfl, -, -⟩ := Model.exists_twist hP₂ hm he hf hi ho
  exact ⟨t, hU, h2 ⟨(S', t), hU⟩ hne⟩

end Composite

section Closure

variable {K : FramedSlice} {D D' : K.FloerData} {X : Bordism Y Y'}
  {L : Bordism (Fin.cons K Y) (Fin.cons K Y')} {R : Bordism (fun _ : Fin 1 => K) fun _ : Fin 1 => K}
  {j : OpenPartialHomeomorph L.Space X.Space} {j' : OpenPartialHomeomorph R.Space X.Space}

/-- **The sum over the structures on a closure.** -/
theorem IsClosure.exists_hasPairSums (h : X.IsClosure L R j j')
    {M₁ : L.Model (consData D N) (consData D' N')} {M₂ : R.Model (fun _ => D') fun _ => D}
    {W₁ : M₁.bundle.Ends (Sum.elim (fun b => (bif b then D' else D).toSliceDatum)
      (Sum.elim (fun i => (N i).toSliceDatum) fun i => (N' i).toSliceDatum))
      (Sum.elim (fun b => bif b then 1 else -1) (Sum.elim (fun _ => -1) fun _ => 1))}
    (hW₁ : ∀ k, W₁.toEnd k = M₁.ends.toEnd (closureEnd k))
    {W₂ : M₂.bundle.Ends (Sum.elim (fun b => (bif b then D' else D).toSliceDatum) Empty.elim)
      (Sum.elim (fun b => bif b then -1 else 1) Empty.elim)}
    (hW₂ : ∀ b, W₂.toEnd (.inl b) = M₂.ends.toEnd (bif b then .inl 0 else .inr 0))
    {P₁ : M₁.bundle.Family Unit} {P₂ : M₂.bundle.Family Unit}
    (h₁ : P₁.IsRegularOver W₁ (fun _ _ => ()) univ 0)
    (h₂ : P₂.IsRegularOver W₂ (fun _ _ => ()) univ 0) (hP₂ : P₂.IsOver M₂.ends)
    (hm : P₂.metric () = 1) (he : ∀ m, ∃ k, P₂.neckTerm m = M₂.ends.endTerm k)
    {E : ∀ t : M₂.Twist P₂, t.model.bundle.Ends
      (Sum.elim (fun b => (bif b then D' else D).toSliceDatum) Empty.elim)
      (Sum.elim (fun b => bif b then -1 else 1) Empty.elim)}
    (hE : ∀ t b, (E t).toEnd (.inl b) = t.model.ends.toEnd (bif b then .inl 0 else .inr 0))
    (hEt : ∀ t, (E t).time = t.model.ends.time) {σ σ'}
    (hσ : ∀ x u, (P₁.problem fun _ _ => ()).IsCounted
      {z | z.2 ∈ withLimits W₁.toEnd (Sum.rec u x) ∧ z.1 ∈ univ} (σ x u))
    (hσ' : ∀ y u, (P₂.problem fun _ _ => ()).IsCounted
      {z | z.2 ∈ withLimits W₂.toEnd (Sum.rec u y) ∧ z.1 ∈ univ} (σ' y u)) :
    ∃ (k : ℕ) (S : Fin k → X.Structure N N') (t : Fin k → M₂.Twist P₂),
      (∀ a, (S a).bundle.IsUnionOf M₁.bundle (t a).model.bundle j j') ∧
      (Pairwise fun a b => ¬(S a).IsEquiv (S b)) ∧
      (∀ S' : X.Structure N N', S'.IsComposedOf M₁.toStructure M₂.toStructure j j' →
        (∀ a, ¬S'.IsEquiv (S a)) → ∃ t' : M₂.Twist P₂,
          S'.bundle.IsUnionOf M₁.bundle t'.model.bundle j j' ∧
          ∀ x y w, ¬IsZeroPair W₁ (E t') (P₁.problem fun _ _ => ())
            (t'.family.problem fun _ _ => ()) univ univ x y w) ∧
      HasPairSums W₁ W₂ P₁ P₂ σ σ' (fun a => E (t a)) (fun a => (t a).transport)
        fun a => (t a).family := by
  let ι := {p : X.Structure N N' × M₂.Twist P₂ //
    p.1.bundle.IsUnionOf M₁.bundle p.2.model.bundle j j'}
  let η (t : M₂.Twist P₂) : ∀ k, (Sum.elim (fun b => (bif b then D' else D).toSliceDatum)
      Empty.elim k).Slice → Circle :=
    Sum.rec (Bool.rec (t.phase (.inr 0)) (t.phase (.inl 0))) Empty.rec
  have hF (t : M₂.Twist P₂) : t.transport.IsFlat W₂ (E t) (η t) :=
    t.isFlat.reorder (f := Sum.rec (fun b => bif b then .inl 0 else .inr 0) Empty.rec)
      (Sum.rec hW₂ fun k => k.elim) (Sum.rec (hE t) fun k => k.elim) (hEt t)
        (Sum.rec (Bool.rec .rfl .rfl) fun k => k.elim)
  have hη (v : ∀ _ : Bool, K.Slice → ℂ) (hv : ∀ b, v b ∈ gaugeGroup K.Slice) :
      ∃ i : ι, ∀ b y, (η i.1.2 (.inl b) y : ℂ) = v b y := by
    obtain ⟨M₂', f, hf, hi, ho⟩ := M₂.exists_isIso (v := fun _ y => (v true y)⁻¹)
      (v' := fun _ y => (v false y)⁻¹) (fun _ => inv_mem_gaugeGroup (hv true))
      fun _ => inv_mem_gaugeGroup (hv false)
    obtain ⟨t, rfl, hi, ho⟩ := Model.exists_twist hP₂ hm he hf hi ho
    obtain ⟨S, hS⟩ := h.exists_isUnionOf M₁ t.model
    exact ⟨⟨(S, t), hS⟩, Bool.rec (fun y => (ho 0 y).trans (inv_inv _))
      fun y => (hi 0 y).trans (inv_inv _)⟩
  have hmap (t : M₂.Twist P₂) (k : Bool ⊕ Empty) (p) (hp : 0 < (W₂.toEnd k).sign * p.1) :
      (E t).map k p = W₂.map k p := by
    rcases k with (_ | _) | k
    · exact (SpincBundle.End.map_congr (hE t false) (.refl p)).trans
        ((t.model.ends_map_eq M₂ (.inr 0) p hp).trans
          (SpincBundle.End.map_congr (hW₂ false) (.refl p)).symm)
    · exact (SpincBundle.End.map_congr (hE t true) (.refl p)).trans
        ((t.model.ends_map_eq M₂ (.inl 0) p hp).trans
          (SpincBundle.End.map_congr (hW₂ true) (.refl p)).symm)
    · exact k.elim
  have hv {t : M₂.Twist P₂} {f : R.Space → ℂ} (hf : ∀ k s y, 1 ≤ (M₂.ends.toEnd k).sign * s →
      f (M₂.ends.map k (s, y)) = t.phase k y) (k : Bool ⊕ Empty) (s y)
      (hs : 1 ≤ (W₂.toEnd k).sign * s) : f (W₂.map k (s, y)) = (η t k y).1 := by
    rcases k with (_ | _) | k
    · exact (congrArg f (SpincBundle.End.map_congr (hW₂ false) (.refl (s, y)))).trans
        (hf (.inr 0) s y hs)
    · exact (congrArg f (SpincBundle.End.map_congr (hW₂ true) (.refl (s, y)))).trans
        (hf (.inl 0) s y hs)
    · exact k.elim
  obtain ⟨q, hq⟩ := h.exists_hasNecks
  obtain ⟨k, i, h1, h2, h3⟩ := MonopoleKnot.exists_hasPairSums (W := W₁) (W' := W₂) h₁ h₂ hσ hσ'
    (fun i : ι => hF i.1.2) (fun i => i.1.2.carries)
    ((⟨_, Structure.isEquiv_equivalence⟩ : Setoid (X.Structure N N')).comap fun i : ι => i.1.1) hη
    fun i i' c c' a b hab => by
      obtain ⟨f, hf, hfv⟩ := i.1.2.exists_isIso
      obtain ⟨f', hf', hfv'⟩ := i'.1.2.exists_isIso
      exact hq.isMatchedBy_iff (S₁ := M₁.toSpincStructure) (S₂ := M₂.toSpincStructure)
        (N := fun b => (bif b then D' else D).toDatum) (S₂' := i.1.2.model.toSpincStructure)
        (S₂'' := i'.1.2.model.toSpincStructure) (W₁ := W₁) (W₂ := W₂) (W₂' := E i.1.2)
        (W₂'' := E i'.1.2) (S := i.1.1.toSpincStructure) (S' := i'.1.1.toSpincStructure)
        (v := fun k y => η i.1.2 k y) (v' := fun k y => η i'.1.2 k y) (map_closure_left hW₁)
        (map_closure_right hW₂) (hmap _) (hmap _) hf hf' (hv hfv) (hv hfv')
        (fun b => (hF _).mem_gaugeGroup (.inl b)) (fun b => (hF _).mem_gaugeGroup (.inl b)) i.2 i'.2
        hab
  refine ⟨k, fun a => (i a).1.1, fun a => (i a).1.2, fun a => (i a).2, h1, fun S' hS hne => ?_, h3⟩
  obtain ⟨M₂', f, v, v', -, -, hf, hi, ho, hU⟩ := h.exists_model hS
  obtain ⟨t, rfl, -, -⟩ := Model.exists_twist hP₂ hm he hf (v := fun _ => v) (v' := fun _ => v')
    (fun i => Fin.fin_one_eq_zero i ▸ hi) fun i => Fin.fin_one_eq_zero i ▸ ho
  exact ⟨t, hU, h2 ⟨(S', t), hU⟩ hne⟩

end Closure

end FurtherProofs.MonopoleKnot.Bordism
