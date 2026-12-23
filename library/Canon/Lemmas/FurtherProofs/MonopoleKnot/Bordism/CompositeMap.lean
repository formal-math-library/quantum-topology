/-
The numbers of monopoles on composites of bordisms.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.StructureSum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.UnionMap

/-!
# The maps of composites

Two structures on the parts of a composite have finitely many unions with monopoles.  The sum of the
maps of these unions is the composition of the maps of the parts, up to the sign which compares the
orientations.

## Main definition

* `FurtherProofs.MonopoleKnot.Bordism.IsComposite.HasGluedSigns`: the signs of monopoles on a
  composite are the products of the signs on the parts, up to a sign

## Main result

* `FurtherProofs.MonopoleKnot.Bordism.IsComposite.exists_isMap`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Module
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace Bordism

variable {l m n : ℕ} {Y : Fin l → FramedSlice} {Y' : Fin m → FramedSlice}
  {Y'' : Fin n → FramedSlice} {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}
  {N'' : ∀ i, (Y'' i).FloerData}

/-- Sums of matrices which are products. -/
private theorem sum_mapOfMatrix {A B C ι : Type*} [Fintype ι] [Fintype B] [Finite C]
    {m : ι → A → C → ℤ} {f : A → B → ℤ} {g : B → C → ℤ} {e : ℤˣ}
    (h : ∀ x y, ∑ a, m a x y = ∑ u, (e : ℤ) * (f x u * g u y)) :
    ∑ a, mapOfMatrix (m a) = e • mapOfMatrix g ∘ₗ mapOfMatrix f := by
  refine Finsupp.lhom_ext fun x c => Finsupp.ext fun y => ?_
  have h1 : (∑ a, mapOfMatrix (m a) (Finsupp.single x c)) y = c * ∑ a, m a x y := by
    simp [Finsupp.finsetSum_apply, mapOfMatrix_single_apply, Finset.mul_sum]
  rw [LinearMap.sum_apply, h1, h, mapOfMatrix_comp, Units.smul_def, LinearMap.smul_apply,
    Finsupp.smul_apply, mapOfMatrix_single_apply, ← Finset.mul_sum, smul_eq_mul, mul_left_comm]

section Composite

variable {X : Bordism Y Y''} {L : Bordism Y Y'} {R : Bordism Y' Y''}
  {j : OpenPartialHomeomorph L.Space X.Space} {j' : OpenPartialHomeomorph R.Space X.Space}

/-- The bordism is composed of its parts along longer and longer necks, so that the signs of rigid
monopoles on it are the products of the signs on the parts, up to the sign `e`. -/
def IsComposite.HasGluedSigns (_ : X.IsComposite L R j j') (σ : X.SignSystem) (σ₁ : L.SignSystem)
    (σ₂ : R.SignSystem) (e : ℤ) : Prop :=
  ∀ {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData} {N'' : ∀ i, (Y'' i).FloerData}
    {M₁ : L.Model N N'} {M₂ : R.Model N' N''} {S : X.Structure N N''},
    S.bundle.IsUnionOf M₁.bundle M₂.bundle j j' → ∀ {P₁ : M₁.bundle.Family Unit}
      {P₂ : M₂.bundle.Family Unit} (h₁ : P₁.IsOver M₁.ends) (h₂ : P₂.IsOver M₂.ends),
      P₁.metric () = 1 → P₂.metric () = 1 → (∀ x ∈ P₁.core, M₁.ends.time x < 3) →
      (∀ x ∈ P₂.core, M₂.ends.time x < 3) →
    ∃ (s : L.Space → ℝ) (s' : R.Space → ℝ) (X₁ : ℕ → Bordism Y Y'')
      (i : ∀ n, OpenPartialHomeomorph (X₁ n).Space X.Space)
      (hi : ∀ n, (X₁ n).IsInnerDiffeomorphism X (i n)) (M : ∀ n, (X₁ n).Model N N'') (r : ℕ → ℝ)
      (Z : ∀ n, LongNeck M₁.frame s M₂.frame s' (M n).frame (r n))
      (P : ∀ n, (M n).bundle.Family (Unit × Unit)) (hP : ∀ n, (P n).IsOver (M n).ends),
      (∀ n, (M n).bundle.AgreesAlong S.bundle (i n)) ∧
      IsStretching atTop Z M₁.ends.swap M₂.ends (fun n => (M n).ends) P P₁ P₂
        (fun _ _ _ => ((), ())) (fun _ _ => ()) (fun _ _ => ()) ∧
      ∀ x u y {z z'}, IsMatched M₁.ends.swap M₂.ends (P₁.problem fun _ _ => ())
          (P₂.problem fun _ _ => ()) x y z z' →
        (P₁.problem fun _ _ => ()).IsRegular z → (P₂.problem fun _ _ => ()).IsRegular z' →
        z.2 ∈ withLimits M₁.ends.toEnd (limits x u) →
        z'.2 ∈ withLimits M₂.ends.toEnd (limits u y) →
        ∀ v : ∀ n, (Unit × Unit) × ((X₁ n).Space → PairSpace), (∀ᶠ n in atTop,
          v n ∈ ((P n).problem fun _ _ => ((), ())).solutions
            {w | w.2 ∈ withLimits (M n).ends.toEnd (limits x y)} ∧
              ((P n).problem fun _ _ => ((), ())).IsRegular (v n) ∧
                (M n).bundle.pairs.IsBounded (v n).2) →
          (∀ d > 0, ∀ᶠ n in atTop, (M n).bundle.IsWithin d (v n).2 ((Z n).glue z.2 z'.2)) →
          ∀ᶠ n in atTop, (σ.sign (hi n).toIsDiffeomorphism (M n) (hP n).isCylindrical
            (limits x y)).sgn (v n) (((P n).problem fun _ _ => ((), ())).linearization (v n)) =
              e * ((σ₁.sign L.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₁ h₁.isCylindrical
                (limits x u)).sgn z ((P₁.problem fun _ _ => ()).linearization z) *
              (σ₂.sign R.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₂ h₂.isCylindrical
                (limits u y)).sgn z' ((P₂.problem fun _ _ => ()).linearization z'))

/-- **The map of a union with one sign.** -/
private theorem IsComposite.isMap {h : X.IsComposite L R j j'} {σ : X.SignSystem}
    {σ₁ : L.SignSystem} {σ₂ : R.SignSystem} {e : ℤ} (he : h.HasGluedSigns σ σ₁ σ₂ e)
    (hσ : σ.IsCoherent) {M₁ : L.Model N N'} {M₂ : R.Model N' N''} {S : X.Structure N N''}
    (hS : S.bundle.IsUnionOf M₁.bundle M₂.bundle j j') {P₁ : M₁.bundle.Family Unit}
    {P₂ : M₂.bundle.Family Unit} (h₁ : P₁.IsOver M₁.ends) (h₂ : P₂.IsOver M₂.ends)
    (hm₁ : P₁.metric () = 1) (hm₂ : P₂.metric () = 1)
    (hc₁ : ∀ x ∈ P₁.core, M₁.ends.time x < 3) (hc₂ : ∀ x ∈ P₂.core, M₂.ends.time x < 3)
    (hr₁ : P₁.IsRegularOver M₁.ends.swap (fun _ _ => ()) univ 0)
    (hr₂ : P₂.IsRegularOver M₂.ends (fun _ _ => ()) univ 0)
    {γ : (∀ i, (N i).CriticalClass) → (∀ i, (N'' i).CriticalClass) → Type}
    [∀ x y, Fintype (γ x y)]
    {w : ∀ x y, γ x y → (Unit × (L.Space → PairSpace)) × (Unit × (R.Space → PairSpace))}
    {u : ∀ x y, γ x y → ∀ i, (N' i).CriticalClass}
    (hw : ∀ x y, IsPairSystem M₁.ends.swap M₂.ends (P₁.problem fun _ _ => ())
      (P₂.problem fun _ _ => ()) univ univ x y (w x y))
    (hu : ∀ x y j, (w x y j).1.2 ∈ withLimits M₁.ends.toEnd (limits x (u x y j)) ∧
      (w x y j).2.2 ∈ withLimits M₂.ends.toEnd (limits (u x y j) y)) :
    S.IsMap σ (mapOfMatrix fun x y => ∑ j, e *
      ((σ₁.sign L.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₁ h₁.isCylindrical
        (limits x (u x y j))).sgn (w x y j).1
          ((P₁.problem fun _ _ => ()).linearization (w x y j).1) *
      (σ₂.sign R.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₂ h₂.isCylindrical
        (limits (u x y j) y)).sgn (w x y j).2
          ((P₂.problem fun _ _ => ()).linearization (w x y j).2))) := by
  obtain ⟨s, s', X₁, i, hi, M, r, Z, P, hP, hM, hZ, hg⟩ := he hS h₁ h₂ hm₁ hm₂ hc₁ hc₂
  refine Structure.isMap_of_isStretching hσ hi hM Function.bijective_id (fun _ _ => rfl) hP hZ hr₁
    hr₂ (c := fun x _ => x) (c' := fun _ y => y) (fun _ _ => Sum.rec (fun _ => .rfl) fun _ => .rfl)
      hw fun x y j v hv hvd => ?_
  have hz := (hw x y).isZeroPair j
  have hzl := hz.exists_mem_withLimits
  exact hg x (u x y j) y hz.toIsMatched (hr₁.isRegular hz.left hzl.1 hz.hasDimension_left trivial)
    (hr₂.isRegular hz.right hzl.2 hz.hasDimension_right trivial) (hu x y j).1 (hu x y j).2 v hv hvd

/-- **The maps of a composite.** -/
theorem IsComposite.exists_isMap {h : X.IsComposite L R j j'} {σ : X.SignSystem}
    {σ₁ : L.SignSystem} {σ₂ : R.SignSystem} {e : ℤˣ} (he : h.HasGluedSigns σ σ₁ σ₂ e)
    (hσ : σ.IsCoherent) (hσ₁ : σ₁.IsCoherent) (hσ₂ : σ₂.IsCoherent)
    (hσ' : σ₂.AgreesAlong σ₂ (.refl R.Space) 1) (S₁ : L.Structure N N') (S₂ : R.Structure N' N'') :
    ∃ f₁ f₂, S₁.IsMap σ₁ f₁ ∧ S₂.IsMap σ₂ f₂ ∧
      ∃ (k : ℕ) (S : Fin k → X.Structure N N'') (f : Fin k → Chains N →ₗ[ℤ] Chains N''),
        (∀ a, (S a).IsComposedOf S₁ S₂ j j' ∧ (S a).IsMap σ (f a)) ∧
        (Pairwise fun a b => ¬(S a).IsEquiv (S b)) ∧ ∑ a, f a = e • f₂ ∘ₗ f₁ ∧
        ∀ S' : X.Structure N N'', S'.IsComposedOf S₁ S₂ j j' → (∀ a, ¬S'.IsEquiv (S a)) →
          S'.IsMap σ 0 := by
  obtain ⟨M₁, g₁, hg₁⟩ := S₁.exists_model
  obtain ⟨M₂, g₂, hg₂⟩ := S₂.exists_model
  obtain ⟨P₁, hm₁, h₁, hr₁, -, hc₁⟩ := M₁.exists_isRegularOver_lt
  obtain ⟨P₂, hm₂, h₂, hr₂, he₂, hc₂⟩ := M₂.exists_isRegularOver_lt
  let o₁ := σ₁.sign L.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₁ h₁.isCylindrical
  let o₂ := σ₂.sign R.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₂ h₂.isCylindrical
  have hf : ∀ k, M₁.ends.swap.toEnd k = M₁.ends.toEnd k.swap := by rintro (k | k) <;> rfl
  have hr₁' : P₁.IsRegularOver M₁.ends.swap (fun _ _ => ()) univ 0 :=
    hr₁.reorder (Equiv.sumComm _ _).bijective hf rfl
  have hs₁ (x : ∀ i, (N i).CriticalClass) (u : ∀ i, (N' i).CriticalClass) :
      withLimits M₁.ends.swap.toEnd (Sum.rec u x) = withLimits M₁.ends.toEnd (limits x u) :=
    SpincBundle.withLimits_reorder (Equiv.sumComm _ _).bijective hf (by rintro (k | k) <;> rfl)
  have hs₂ (M : R.Model N' N'') (u : ∀ i, (N' i).CriticalClass) (y : ∀ i, (N'' i).CriticalClass) :
      withLimits M.ends.toEnd (Sum.rec u y) = withLimits M.ends.toEnd (limits u y) :=
    congrArg _ (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  let s₁ (x : ∀ i, (N i).CriticalClass) (u : ∀ i, (N' i).CriticalClass)
      (z : Unit × (L.Space → PairSpace)) : ℤ :=
    (o₁ (limits x u)).sgn z ((P₁.problem fun _ _ => ()).linearization z)
  let s₂ (y : ∀ i, (N'' i).CriticalClass) (u : ∀ i, (N' i).CriticalClass)
      (z : Unit × (R.Space → PairSpace)) : ℤ :=
    (o₂ (limits u y)).sgn z ((P₂.problem fun _ _ => ()).linearization z)
  have h3 (x : ∀ i, (N i).CriticalClass) (u : ∀ i, (N' i).CriticalClass) :
      (P₁.problem fun _ _ => ()).IsCounted {z | z.2 ∈ withLimits M₁.ends.swap.toEnd (Sum.rec u x) ∧
        z.1 ∈ univ} (s₁ x u) := by
    rw [hs₁]
    exact hr₁.isCounted (by simp) (hσ₁.isInvariant _ M₁ h₁.isCylindrical _)
  have h4 (y : ∀ i, (N'' i).CriticalClass) (u : ∀ i, (N' i).CriticalClass) :
      (P₂.problem fun _ _ => ()).IsCounted {z | z.2 ∈ withLimits M₂.ends.toEnd (Sum.rec u y) ∧
        z.1 ∈ univ} (s₂ y u) := by
    rw [hs₂]
    exact hr₂.isCounted (by simp) (hσ₂.isInvariant _ M₂ h₂.isCylindrical _)
  obtain ⟨k, S, t, hS, hne, hS', hsum⟩ := h.exists_hasPairSums hr₁' hr₂ h₂ hm₂ he₂ h3 h4
  choose γ hγ w u hw hu hsum using hsum
  refine ⟨M₁.map o₁, M₂.map o₂, S₁.isMap_of_isEquiv σ₁ ⟨_, hg₁⟩ h₁ hr₁,
    S₂.isMap_of_isEquiv σ₂ ⟨_, hg₂⟩ h₂ hr₂, k, S, fun a => mapOfMatrix fun x y => ∑ j, e *
      ((o₁ (limits x (u x y a j))).sgn (w x y a j).1
        ((P₁.problem fun _ _ => ()).linearization (w x y a j).1) *
      (σ₂.sign R.isInnerDiffeomorphism_refl.toIsDiffeomorphism (t a).model
        (t a).isOver.isCylindrical (limits (u x y a j) y)).sgn (w x y a j).2
          (((t a).family.problem fun _ _ => ()).linearization (w x y a j).2)),
    fun a => ⟨?_, ?_⟩, hne, ?_, fun S' h5 h6 => ?_⟩
  · obtain ⟨_, h5, h6⟩ := hS a
    obtain ⟨_, h7, -⟩ := (t a).exists_isIso
    exact ⟨⟨_, by simpa using hg₁.symm.trans h5⟩, _, by simpa using (hg₂.symm.trans h7).trans h6⟩
  · exact IsComposite.isMap (h := h) he hσ (hS a) h₁ (t a).isOver hm₁ (t a).metric_eq_one hc₁
      ((t a).time_lt 3 three_pos hc₂) hr₁'
      ((t a).isFlat.isRegularOver (t a).isOver (t a).carries hr₂) (fun x y => hw x y a)
        fun x y j => ⟨hs₁ x _ ▸ (hu x y a j).1, hs₂ _ _ y ▸ (hu x y a j).2⟩
  · have (i : Fin l) : Finite (N i).CriticalClass := (N i).isRegular.finite_criticalClass
    have (i : Fin m) : Finite (N' i).CriticalClass := (N' i).isRegular.finite_criticalClass
    have (i : Fin n) : Finite (N'' i).CriticalClass := (N'' i).isRegular.finite_criticalClass
    have := Fintype.ofFinite (∀ i, (N' i).CriticalClass)
    refine sum_mapOfMatrix fun x y => ?_
    have h5 := (hsum x y fun _ => e).trans (finsum_eq_sum_of_fintype _)
    have h6 (v : ∀ i, (N' i).CriticalClass) := congrArg₂ (· * ·)
      (congrArg (fun V : Set (L.Space → PairSpace) => (P₁.problem fun _ _ => ()).count
        {z | z.2 ∈ V ∧ z.1 ∈ univ} (s₁ x v)) (hs₁ x v))
      (congrArg (fun V : Set (R.Space → PairSpace) => (P₂.problem fun _ _ => ()).count
        {z | z.2 ∈ V ∧ z.1 ∈ univ} (s₂ y v)) (hs₂ M₂ v y))
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_).trans
      (h5.trans (Finset.sum_congr rfl fun v _ => congrArg ((e : ℤ) * ·) (h6 v)))
    have hz := (hw x y a).isZeroPair j
    exact congrArg (fun i => e * (s₁ x (u x y a j) (w x y a j).1 * i)) ((t a).sgn_eq hσ'
      h₂.isCylindrical hz.right (((t a).isFlat.isRegularOver (t a).isOver (t a).carries
        hr₂).isRegular hz.right hz.exists_mem_withLimits.2 hz.hasDimension_right trivial)
          (hs₂ _ _ y ▸ (hu x y a j).2)).symm
  · obtain ⟨⟨_, h7⟩, _, h8⟩ := h5
    have h7 := hg₁.trans h7
    have h8 := hg₂.trans h8
    rw [OpenPartialHomeomorph.refl_trans] at h7 h8
    obtain ⟨t', hU, h9⟩ := hS' S' ⟨⟨_, h7⟩, _, h8⟩ h6
    have h10 := IsComposite.isMap (h := h) he hσ hU h₁ t'.isOver hm₁ t'.metric_eq_one hc₁
      (t'.time_lt 3 three_pos hc₂) hr₁' (t'.isFlat.isRegularOver t'.isOver t'.carries hr₂)
        (γ := fun _ _ => Empty) (w := fun _ _ => Empty.elim) (u := fun _ _ => Empty.elim)
          (fun x y => ⟨fun j => j.elim, fun w hw => (h9 x y w hw).elim⟩) fun _ _ j => j.elim
    convert h10
    exact Finsupp.lhom_ext fun x c => by simp [mapOfMatrix]

end Composite

end Bordism

end FurtherProofs.MonopoleKnot
