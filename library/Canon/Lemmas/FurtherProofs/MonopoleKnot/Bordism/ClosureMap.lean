/-
The numbers of monopoles on a bordism two ends of which are joined.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.StructureSum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.UnionMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Values

/-!
# The maps of closures

Two ends of a bordism `L` are joined by a bordism `R` from a slice with one generator to itself.
Structures on `L` and `R` have finitely many unions with monopoles, and the sum of the maps of these
unions is the part of the map of `L` with this generator at both ends, times the coefficient of the
map of `R`, up to the sign which compares the orientations.

## Main definitions

* `FurtherProofs.MonopoleKnot.Bordism.consLimits`: the critical classes at the ends of `L`
* `FurtherProofs.MonopoleKnot.Bordism.IsClosure.HasGluedSigns`: the signs of monopoles on a
  closure are the products of the signs on the parts, up to a sign

## Main result

* `FurtherProofs.MonopoleKnot.Bordism.IsClosure.exists_isMap`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Module
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace Bordism

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {K : FramedSlice}
  {D : K.FloerData} {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData} {X : Bordism Y Y'}
  {L : Bordism (Fin.cons K Y) (Fin.cons K Y')} {R : Bordism (fun _ : Fin 1 => K) fun _ : Fin 1 => K}
  {j : OpenPartialHomeomorph L.Space X.Space} {j' : OpenPartialHomeomorph R.Space X.Space}

/-- The class `s` and the classes of the other slices. -/
abbrev consLimits (s : D.CriticalClass) (x : ∀ i, (N i).CriticalClass)
    (y : ∀ i, (N' i).CriticalClass) :
    ∀ k, (slices (consData D N) (consData D N') k).CriticalClass :=
  limits (N := consData D N) (N' := consData D N')
    (Fin.cons (α := fun i => (consData D N i).CriticalClass) s x)
    (Fin.cons (α := fun i => (consData D N' i).CriticalClass) s y)

/-- A coefficient of the part of a map where the first generator is `s`. -/
private theorem restrictFirst_mapOfMatrix [Finite (∀ i, (consData D N' i).CriticalClass)]
    (s : D.CriticalClass) (f) (x : ∀ i, (N i).CriticalClass) (c : ℤ)
    (y : ∀ i, (N' i).CriticalClass) :
    restrictFirst (N := N) (N' := N') s (mapOfMatrix f) (Finsupp.single x c) y =
      c * f (Fin.cons (α := fun i => (consData D N i).CriticalClass) s x)
        (Fin.cons (α := fun i => (consData D N' i).CriticalClass) s y) :=
  (congrArg (fun v => mapOfMatrix f v _) Finsupp.mapDomain_single).trans
    (mapOfMatrix_single_apply ..)

/-- Two ends are joined along longer and longer necks, so that the signs of rigid monopoles on the
bordism are the products of the signs on the parts, up to the sign `e`, where the limits on the neck
are in the class `s`. -/
def IsClosure.HasGluedSigns (_ : X.IsClosure L R j j') (σ : X.SignSystem) (σ₁ : L.SignSystem)
    (σ₂ : R.SignSystem) (s : D.CriticalClass) (e : ℤ) : Prop :=
  ∀ {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}
    {M₁ : L.Model (consData D N) (consData D N')} {M₂ : R.Model (fun _ => D) fun _ => D}
    {W' : M₁.bundle.Ends (Sum.elim (fun b => (bif b then D else D).toSliceDatum)
      (Sum.elim (fun i => (N i).toSliceDatum) fun i => (N' i).toSliceDatum))
      (Sum.elim (fun b => bif b then 1 else -1) (Sum.elim (fun _ => -1) fun _ => 1))}
    {W'' : M₂.bundle.Ends (Sum.elim (fun b => (bif b then D else D).toSliceDatum) Empty.elim)
      (Sum.elim (fun b => bif b then -1 else 1) Empty.elim)},
    (∀ k, W'.toEnd k = M₁.ends.toEnd (closureEnd k)) → W'.time = M₁.ends.time →
    (∀ b, W''.toEnd (.inl b) = M₂.ends.toEnd (bif b then .inl 0 else .inr 0)) →
    W''.time = M₂.ends.time → ∀ {S : X.Structure N N'},
    S.bundle.IsUnionOf M₁.bundle M₂.bundle j j' → ∀ {P₁ : M₁.bundle.Family Unit}
      {P₂ : M₂.bundle.Family Unit} (h₁ : P₁.IsOver M₁.ends) (h₂ : P₂.IsOver M₂.ends),
      P₁.metric () = 1 → P₂.metric () = 1 → (∀ x ∈ P₁.core, M₁.ends.time x < 3) →
      (∀ x ∈ P₂.core, M₂.ends.time x < 3) →
    ∃ (t : L.Space → ℝ) (t' : R.Space → ℝ) (X₁ : ℕ → Bordism Y Y')
      (i : ∀ n, OpenPartialHomeomorph (X₁ n).Space X.Space)
      (hi : ∀ n, (X₁ n).IsInnerDiffeomorphism X (i n)) (M : ∀ n, (X₁ n).Model N N') (r : ℕ → ℝ)
      (Z : ∀ n, LongNeck M₁.frame t M₂.frame t' (M n).frame (r n))
      (W : ∀ n, (M n).bundle.Ends (Sum.elim (Sum.elim (fun i => (N i).toSliceDatum)
        fun i => (N' i).toSliceDatum) Empty.elim)
          (Sum.elim (Sum.elim (fun _ => -1) fun _ => 1) Empty.elim))
      (P : ∀ n, (M n).bundle.Family (Unit × Unit)) (hP : ∀ n, (P n).IsCylindrical (M n).ends),
      (∀ n, (M n).bundle.AgreesAlong S.bundle (i n)) ∧ (∀ n, (P n).IsOver (W n)) ∧
      (∀ n k, (W n).toEnd (.inl k) = (M n).ends.toEnd k) ∧
      IsStretching atTop Z W' W'' W P P₁ P₂ (fun _ _ _ => ((), ())) (fun _ _ => ())
        (fun _ _ => ()) ∧
      ∀ x y {z z'}, IsMatched W' W'' (P₁.problem fun _ _ => ()) (P₂.problem fun _ _ => ())
          (limits x y) (fun k => k.elim) z z' →
        (P₁.problem fun _ _ => ()).IsRegular z → (P₂.problem fun _ _ => ()).IsRegular z' →
        z.2 ∈ withLimits M₁.ends.toEnd (consLimits s x y) →
        z'.2 ∈ withLimits M₂.ends.toEnd (limits (fun _ => s) fun _ => s) →
        ∀ v : ∀ n, (Unit × Unit) × ((X₁ n).Space → PairSpace), (∀ᶠ n in atTop,
          v n ∈ ((P n).problem fun _ _ => ((), ())).solutions
            {w | w.2 ∈ withLimits (M n).ends.toEnd (limits x y)} ∧
              ((P n).problem fun _ _ => ((), ())).IsRegular (v n) ∧
                (M n).bundle.pairs.IsBounded (v n).2) →
          (∀ d > 0, ∀ᶠ n in atTop, (M n).bundle.IsWithin d (v n).2 ((Z n).glue z.2 z'.2)) →
          ∀ᶠ n in atTop, (σ.sign (hi n).toIsDiffeomorphism (M n) (hP n) (limits x y)).sgn (v n)
            (((P n).problem fun _ _ => ((), ())).linearization (v n)) =
              e * ((σ₁.sign L.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₁ h₁.isCylindrical
                (consLimits s x y)).sgn z ((P₁.problem fun _ _ => ()).linearization z) *
              (σ₂.sign R.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₂ h₂.isCylindrical
                (limits (fun _ => s) fun _ => s)).sgn z'
                  ((P₂.problem fun _ _ => ()).linearization z'))

/-- **The map of a closure with one sign.** -/
private theorem IsClosure.isMap {h : X.IsClosure L R j j'} {σ : X.SignSystem}
    {σ₁ : L.SignSystem} {σ₂ : R.SignSystem} {s : D.CriticalClass} {e : ℤ}
    (he : h.HasGluedSigns σ σ₁ σ₂ s e)
    (hσ : σ.IsCoherent) {M₁ : L.Model (consData D N) (consData D N')}
    {M₂ : R.Model (fun _ => D) fun _ => D}
    {W' : M₁.bundle.Ends (Sum.elim (fun b => (bif b then D else D).toSliceDatum)
      (Sum.elim (fun i => (N i).toSliceDatum) fun i => (N' i).toSliceDatum))
      (Sum.elim (fun b => bif b then 1 else -1) (Sum.elim (fun _ => -1) fun _ => 1))}
    {W'' : M₂.bundle.Ends (Sum.elim (fun b => (bif b then D else D).toSliceDatum) Empty.elim)
      (Sum.elim (fun b => bif b then -1 else 1) Empty.elim)}
    (hW' : ∀ k, W'.toEnd k = M₁.ends.toEnd (closureEnd k)) (ht' : W'.time = M₁.ends.time)
    (hW'' : ∀ b, W''.toEnd (.inl b) = M₂.ends.toEnd (bif b then .inl 0 else .inr 0))
    (ht'' : W''.time = M₂.ends.time) {S : X.Structure N N'}
    (hS : S.bundle.IsUnionOf M₁.bundle M₂.bundle j j') {P₁ : M₁.bundle.Family Unit}
    {P₂ : M₂.bundle.Family Unit} (h₁ : P₁.IsOver M₁.ends) (h₂ : P₂.IsOver M₂.ends)
    (hm₁ : P₁.metric () = 1) (hm₂ : P₂.metric () = 1)
    (hc₁ : ∀ x ∈ P₁.core, M₁.ends.time x < 3) (hc₂ : ∀ x ∈ P₂.core, M₂.ends.time x < 3)
    (hr₁ : P₁.IsRegularOver W' (fun _ _ => ()) univ 0)
    (hr₂ : P₂.IsRegularOver W'' (fun _ _ => ()) univ 0)
    {γ : (∀ i, (N i).CriticalClass) → (∀ i, (N' i).CriticalClass) → Type}
    [∀ x y, Fintype (γ x y)]
    {w : ∀ x y, γ x y → (Unit × (L.Space → PairSpace)) × (Unit × (R.Space → PairSpace))}
    (hw : ∀ x y, IsPairSystem W' W'' (P₁.problem fun _ _ => ()) (P₂.problem fun _ _ => ()) univ univ
      (limits x y) (fun k => k.elim) (w x y))
    (hu : ∀ x y j, (w x y j).1.2 ∈ withLimits M₁.ends.toEnd (consLimits s x y) ∧
      (w x y j).2.2 ∈ withLimits M₂.ends.toEnd (limits (fun _ => s) fun _ => s)) :
    S.IsMap σ (mapOfMatrix fun x y => ∑ j, e *
      ((σ₁.sign L.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₁ h₁.isCylindrical
        (consLimits s x y)).sgn (w x y j).1 ((P₁.problem fun _ _ => ()).linearization (w x y j).1) *
      (σ₂.sign R.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₂ h₂.isCylindrical
        (limits (fun _ => s) fun _ => s)).sgn (w x y j).2
          ((P₂.problem fun _ _ => ()).linearization (w x y j).2))) := by
  obtain ⟨t, t', X₁, i, hi, M, r, Z, W, P, hP', hM, hP, hW, hZ, hg⟩ :=
    he hW' ht' hW'' ht'' hS h₁ h₂ hm₁ hm₂ hc₁ hc₂
  have hf : Function.Bijective (Sum.inl : Fin m ⊕ Fin n → (Fin m ⊕ Fin n) ⊕ Empty) :=
    ⟨Sum.inl_injective, Sum.rec (fun k => ⟨k, rfl⟩) fun k => k.elim⟩
  refine Structure.isMap_of_isStretching hσ hi hM hf (fun n k => (hW n k).symm) hP hZ hr₁ hr₂
    (c := limits) (c' := fun _ _ k => k.elim) (fun _ _ _ => .rfl) hw fun x y j v hv hvd => ?_
  have hz := (hw x y).isZeroPair j
  have hzl := hz.exists_mem_withLimits
  exact hg x y hz.toIsMatched (hr₁.isRegular hz.left hzl.1 hz.hasDimension_left trivial)
    (hr₂.isRegular hz.right hzl.2 hz.hasDimension_right trivial) (hu x y j).1 (hu x y j).2 v hv hvd

/-- **The maps of a closure.** -/
theorem IsClosure.exists_isMap {h : X.IsClosure L R j j'} {σ : X.SignSystem} {σ₁ : L.SignSystem}
    {σ₂ : R.SignSystem} {s : D.CriticalClass} (hs : ∀ a, a = s) {e : ℤˣ}
    (he : h.HasGluedSigns σ σ₁ σ₂ s e) (hσ : σ.IsCoherent) (hσ₁ : σ₁.IsCoherent)
    (hσ₂ : σ₂.IsCoherent) (hσ' : σ₂.AgreesAlong σ₂ (.refl R.Space) 1)
    (S₁ : L.Structure (consData D N) (consData D N')) (S₂ : R.Structure (fun _ => D) fun _ => D) :
    ∃ f₁ f₂, S₁.IsMap σ₁ f₁ ∧ S₂.IsMap σ₂ f₂ ∧
      ∃ (k : ℕ) (S : Fin k → X.Structure N N') (f : Fin k → Chains N →ₗ[ℤ] Chains N'),
        (∀ a, (S a).IsComposedOf S₁ S₂ j j' ∧ (S a).IsMap σ (f a)) ∧
        (Pairwise fun a b => ¬(S a).IsEquiv (S b)) ∧
        ∑ a, f a = (e * f₂ (Finsupp.single (fun _ => s) 1) fun _ => s) • restrictFirst s f₁ ∧
        ∀ S' : X.Structure N N', S'.IsComposedOf S₁ S₂ j j' → (∀ a, ¬S'.IsEquiv (S a)) →
          S'.IsMap σ 0 := by
  obtain ⟨M₁, g₁, hg₁⟩ := S₁.exists_model
  obtain ⟨M₂, g₂, hg₂⟩ := S₂.exists_model
  obtain ⟨P₁, hm₁, h₁, hr₁, -, hc₁⟩ := M₁.exists_isRegularOver_lt
  obtain ⟨P₂, hm₂, h₂, hr₂, he₂, hc₂⟩ := M₂.exists_isRegularOver_lt
  obtain ⟨W', hW', ht'⟩ := exists_ends_closure_left M₁
  choose E hE hEt using fun M : R.Model (fun _ => D) fun _ => D => exists_ends_closure_right M
  have hb : Function.Bijective (Sum.elim (fun b => bif b then .inl 0 else .inr 0) Empty.elim :
    Bool ⊕ Empty → Fin 1 ⊕ Fin 1) := by decide
  let o₁ := σ₁.sign L.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₁ h₁.isCylindrical
  let o₂ := σ₂.sign R.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₂ h₂.isCylindrical
  have hr₁' := hr₁.reorder bijective_closureEnd hW' ht'
  have hr₂' (M : R.Model (fun _ => D) fun _ => D) {P : M.bundle.Family Unit}
      (hr : P.IsRegularOver M.ends (fun _ _ => ()) univ 0) :
      P.IsRegularOver (E M) (fun _ _ => ()) univ 0 :=
    hr.reorder hb (Sum.rec (hE M) fun k => k.elim) (hEt M)
  -- the limits
  have hs₁ (c : ∀ k : Fin m ⊕ Fin n, (slices N N' k).CriticalClass)
      (u : ∀ b : Bool, (bif b then D else D).toSliceDatum.CriticalClass) :
      withLimits W'.toEnd (Sum.rec u c) =
        withLimits M₁.ends.toEnd (consLimits s (fun i => c (.inl i)) fun i => c (.inr i)) :=
    SpincBundle.withLimits_reorder bijective_closureEnd hW' (by
      rintro ((_ | _) | k | k)
      exacts [heq_of_eq (hs _), heq_of_eq (hs _), .rfl, .rfl])
  have hs₂ (M : R.Model (fun _ => D) fun _ => D)
      (c : ∀ k : Empty, (k.elim : SliceDatum).CriticalClass)
      (u : ∀ b : Bool, (bif b then D else D).toSliceDatum.CriticalClass) :
      withLimits (E M).toEnd (Sum.rec u c) =
        withLimits M.ends.toEnd (limits (fun _ => s) fun _ => s) :=
    SpincBundle.withLimits_reorder hb (Sum.rec (hE M) fun k => k.elim) (by
      rintro ((_ | _) | k)
      exacts [heq_of_eq (hs _), heq_of_eq (hs _), k.elim])
  let s₁ (c : ∀ k : Fin m ⊕ Fin n, (slices N N' k).CriticalClass)
      (_ : ∀ b : Bool, (bif b then D else D).toSliceDatum.CriticalClass)
      (z : Unit × (L.Space → PairSpace)) : ℤ :=
    (o₁ (consLimits s (fun i => c (.inl i)) fun i => c (.inr i))).sgn z
      ((P₁.problem fun _ _ => ()).linearization z)
  let s₂ (_ : ∀ k : Empty, (k.elim : SliceDatum).CriticalClass)
      (_ : ∀ b : Bool, (bif b then D else D).toSliceDatum.CriticalClass)
      (z : Unit × (R.Space → PairSpace)) : ℤ :=
    (o₂ (limits (fun _ => s) fun _ => s)).sgn z ((P₂.problem fun _ _ => ()).linearization z)
  have h3 (c : ∀ k : Fin m ⊕ Fin n, (slices N N' k).CriticalClass)
      (u : ∀ b : Bool, (bif b then D else D).toSliceDatum.CriticalClass) :
      (P₁.problem fun _ _ => ()).IsCounted {z | z.2 ∈ withLimits W'.toEnd (Sum.rec u c) ∧
        z.1 ∈ univ} (s₁ c u) := by
    rw [hs₁]
    exact hr₁.isCounted (by simp) (hσ₁.isInvariant _ M₁ h₁.isCylindrical _)
  have h4 (c : ∀ k : Empty, (k.elim : SliceDatum).CriticalClass)
      (u : ∀ b : Bool, (bif b then D else D).toSliceDatum.CriticalClass) :
      (P₂.problem fun _ _ => ()).IsCounted {z | z.2 ∈ withLimits (E M₂).toEnd (Sum.rec u c) ∧
        z.1 ∈ univ} (s₂ c u) := by
    rw [hs₂]
    exact hr₂.isCounted (by simp) (hσ₂.isInvariant _ M₂ h₂.isCylindrical _)
  obtain ⟨k, S, t, hS, hne, hS', hsum⟩ := h.exists_hasPairSums hW' (hE M₂) hr₁' (hr₂' M₂ hr₂) h₂ hm₂
    he₂ (fun t => hE t.model) (fun t => hEt t.model) h3 h4
  choose γ hγ w u hw hu hsum using fun (x : ∀ i, (N i).CriticalClass)
    (y : ∀ i, (N' i).CriticalClass) => hsum (limits x y) fun k => k.elim
  have hr₂'' (t : M₂.Twist P₂) := t.isFlat.isRegularOver t.isOver t.carries hr₂
  refine ⟨M₁.map o₁, M₂.map o₂, S₁.isMap_of_isEquiv σ₁ ⟨_, hg₁⟩ h₁ hr₁,
    S₂.isMap_of_isEquiv σ₂ ⟨_, hg₂⟩ h₂ hr₂, k, S, fun a => mapOfMatrix fun x y => ∑ j, e *
      ((o₁ (consLimits s x y)).sgn (w x y a j).1
        ((P₁.problem fun _ _ => ()).linearization (w x y a j).1) *
      (σ₂.sign R.isInnerDiffeomorphism_refl.toIsDiffeomorphism (t a).model
        (t a).isOver.isCylindrical (limits (fun _ => s) fun _ => s)).sgn (w x y a j).2
          (((t a).family.problem fun _ _ => ()).linearization (w x y a j).2)),
    fun a => ⟨?_, ?_⟩, hne, ?_, fun S' h5 h6 => ?_⟩
  · obtain ⟨_, h5, h6⟩ := hS a
    obtain ⟨_, h7, -⟩ := (t a).exists_isIso
    exact ⟨⟨_, by simpa using hg₁.symm.trans h5⟩, _, by simpa using (hg₂.symm.trans h7).trans h6⟩
  · exact IsClosure.isMap (h := h) he hσ hW' ht' (hE _) (hEt _) (hS a) h₁ (t a).isOver hm₁
      (t a).metric_eq_one hc₁
      ((t a).time_lt 3 three_pos hc₂) hr₁' (hr₂' _ (hr₂'' (t a))) (fun x y => hw x y a)
        fun x y j => ⟨hs₁ (limits x y) _ ▸ (hu x y a j).1, hs₂ _ _ _ ▸ (hu x y a j).2⟩
  · have (i : Fin n) : Finite (N' i).CriticalClass := (N' i).isRegular.finite_criticalClass
    have (i : Fin (n + 1)) : Finite (consData D N' i).CriticalClass :=
      (consData D N' i).isRegular.finite_criticalClass
    have (_ : Fin 1) : Finite D.CriticalClass := D.isRegular.finite_criticalClass
    let _ : Unique (∀ b : Bool, (bif b then D else D).toSliceDatum.CriticalClass) :=
      { default := fun | true => s | false => s
        uniq := fun u => funext fun | true => hs _ | false => hs _ }
    refine Finsupp.lhom_ext fun x c => Finsupp.ext fun y => ?_
    have h5 := (hsum x y fun _ => e).trans (finsum_unique _)
    have h6 := congrArg₂ (· * ·)
      (congrArg (fun V : Set (L.Space → PairSpace) => (P₁.problem fun _ _ => ()).count
        {z | z.2 ∈ V ∧ z.1 ∈ univ} (s₁ (limits x y) default)) (hs₁ (limits x y) default))
      (congrArg (fun V : Set (R.Space → PairSpace) => (P₂.problem fun _ _ => ()).count
        {z | z.2 ∈ V ∧ z.1 ∈ univ} (s₂ (fun k => k.elim) default))
          (hs₂ M₂ (fun k => k.elim) default))
    have h7 (a) : ∑ j, (e : ℤ) * ((o₁ (consLimits s x y)).sgn (w x y a j).1
        ((P₁.problem fun _ _ => ()).linearization (w x y a j).1) *
      (σ₂.sign R.isInnerDiffeomorphism_refl.toIsDiffeomorphism (t a).model
        (t a).isOver.isCylindrical (limits (fun _ => s) fun _ => s)).sgn (w x y a j).2
          (((t a).family.problem fun _ _ => ()).linearization (w x y a j).2)) =
        ∑ j, (e : ℤ) * (s₁ (limits x y) (u x y a j) (w x y a j).1 *
          s₂ (fun k => k.elim) (u x y a j)
            ((w x y a j).2.1, (t a).transport.carry (w x y a j).2.2)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hz := (hw x y a).isZeroPair j
      have hv : (w x y a j).2.2 ∈ withLimits (t a).model.ends.toEnd
          (limits (fun _ => s) fun _ => s) := hs₂ _ _ _ ▸ (hu x y a j).2
      exact congrArg (fun i => e * (s₁ (limits x y) (u x y a j) (w x y a j).1 * i))
        ((t a).sgn_eq hσ' h₂.isCylindrical hz.right
          ((hr₂'' (t a)).isRegular hz.right ⟨_, hv⟩ hz.hasDimension_right trivial) hv).symm
    have h8 := ((Finset.sum_congr rfl fun a _ => h7 a).trans h5).trans (congrArg ((e : ℤ) * ·) h6)
    have h9 := restrictFirst_mapOfMatrix (N := N) (N' := N') s (fun x y =>
      (P₁.problem fun _ _ => ()).count
        {z | z.2 ∈ withLimits M₁.ends.toEnd (limits x y) ∧ z.1 ∈ univ} fun z =>
        (o₁ (limits x y)).sgn z ((P₁.problem fun _ _ => ()).linearization z)) x c y
    have h10 := mapOfMatrix_single_apply (R := ℤ) (fun x y => (P₂.problem fun _ _ => ()).count
      {z | z.2 ∈ withLimits M₂.ends.toEnd (limits x y) ∧ z.1 ∈ univ} fun z =>
        (o₂ (limits x y)).sgn z ((P₂.problem fun _ _ => ()).linearization z))
          (fun _ : Fin 1 => s) 1 fun _ : Fin 1 => s
    rw [LinearMap.sum_apply, Finsupp.finsetSum_apply]
    refine ((Finset.sum_congr rfl fun a _ => mapOfMatrix_single_apply _ x c y).trans
      (Finset.mul_sum _ _ _).symm).trans ((congrArg (c * ·) h8).trans (Eq.trans ?_
        (congrArg₂ (fun a b : ℤ => (e * a) * b) h10 h9).symm))
    rw [one_mul]
    exact (fun a b : ℤ => by ring : ∀ a b : ℤ, c * (e * (a * b)) = e * b * (c * a)) _ _
  · obtain ⟨⟨_, h7⟩, _, h8⟩ := h5
    have h7 := hg₁.trans h7
    have h8 := hg₂.trans h8
    rw [OpenPartialHomeomorph.refl_trans] at h7 h8
    obtain ⟨t', hU, h9⟩ := hS' S' ⟨⟨_, h7⟩, _, h8⟩ h6
    have h10 := IsClosure.isMap (h := h) he hσ hW' ht' (hE _) (hEt _) hU h₁ t'.isOver hm₁
      t'.metric_eq_one hc₁
      (t'.time_lt 3 three_pos hc₂) hr₁' (hr₂' _ (hr₂'' t')) (γ := fun _ _ => Empty)
        (w := fun _ _ => Empty.elim)
          (fun x y => ⟨fun j => j.elim, fun w hw => (h9 _ _ w hw).elim⟩) fun _ _ j => j.elim
    convert h10
    exact Finsupp.lhom_ext fun x c => by simp [mapOfMatrix]

end Bordism

end FurtherProofs.MonopoleKnot
