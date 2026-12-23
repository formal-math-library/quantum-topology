/-
The skew Howe functor from the idempotented quantum group of gl_m to webs exists.
-/
import Canon.Lemmas.FoamCategories.SkewHowe.Powers
import Canon.Lemmas.QuantumGroup.Idempotented

/-!
# Existence of the skew Howe functor

The free algebra on the letters `E_i`, `F_i` acts on the families `(f_μ : λ → μ)_μ` of morphisms
of webs by composing with ladders; on families supported at one bounded weight the relations of
`U̇_q(gl_m)` act by zero, so evaluation at the identity of `λ` gives the functor.

* `FoamCat.nonempty_skewHoweFunctor`: the functor exists for all `n` and `m`.
-/

open CategoryTheory PresentedBicategory QuantumGroup Skein Skein.CKM
  Skein.PlanarWebSignature Skein.PlanarWebCategory

namespace FoamCat

variable {m : ℕ} (n : ℕ)

noncomputable section

/-- The families of morphisms out of a weight. -/
abbrev SkewHoweTarget (lam : Fin m → ℤ) : Type _ :=
  ∀ mu : Fin m → ℤ, weightObj n lam ⟶ weightObj n mu

variable (lam : Fin m → ℤ)

/-- A letter composes a family with the ladder of its generator. -/
def ladderOp (s : ℤˣ × Fin (m - 1)) : Module.End (RatFunc ℚ) (SkewHoweTarget n lam) :=
  LinearMap.pi fun mu =>
    (Linear.rightComp (RatFunc ℚ) (weightObj n lam)
        (ladderRung n s.1 s.2 (mu - signedRoot s.1 s.2) mu (sub_add_cancel _ _))).comp
      (LinearMap.proj (mu - signedRoot s.1 s.2))

/-- The free algebra acting on families by ladders. -/
def ladderRep : FreeAlgebra (RatFunc ℚ) (ℤˣ × Fin (m - 1)) →ₐ[(RatFunc ℚ)] Module.End (RatFunc ℚ)
    (SkewHoweTarget n lam) :=
  FreeAlgebra.lift (RatFunc ℚ) (ladderOp n lam)

/-- A component of the image of a family under a letter. -/
theorem ladderRep_ι_apply (s : ℤˣ × Fin (m - 1)) (f : SkewHoweTarget n lam) {nu mu : Fin m → ℤ}
    (h : nu + signedRoot s.1 s.2 = mu) :
    ladderRep n lam (FreeAlgebra.ι (RatFunc ℚ) s) f mu = f nu ≫ ladderRung n s.1 s.2 nu mu h := by
  obtain rfl : nu = mu - signedRoot s.1 s.2 := by rw [← h, add_sub_cancel_right]
  rw [ladderRep, FreeAlgebra.lift_ι_apply]
  rfl

open Classical in
/-- The family supported at one weight. -/
def famAt (mu : Fin m → ℤ) : (weightObj n lam ⟶ weightObj n mu) →ₗ[(RatFunc ℚ)]
    SkewHoweTarget n lam :=
  LinearMap.single (RatFunc ℚ) (fun nu : Fin m → ℤ => weightObj n lam ⟶ weightObj n nu) mu

/-- The component at the weight of the support. -/
theorem famAt_same (mu : Fin m → ℤ) (z : weightObj n lam ⟶ weightObj n mu) :
    famAt n lam mu z mu = z := by
  simp [famAt]

/-- The other components. -/
theorem famAt_of_ne {mu nu : Fin m → ℤ} (h : nu ≠ mu) (z : weightObj n lam ⟶ weightObj n mu) :
    famAt n lam mu z nu = 0 := by
  simp [famAt, h]

/-- A letter moves the support and composes with the ladder. -/
theorem ladderRep_ι_famAt (s : ℤˣ × Fin (m - 1)) {nu mu : Fin m → ℤ}
    (h : nu + signedRoot s.1 s.2 = mu) (z : weightObj n lam ⟶ weightObj n nu) :
    ladderRep n lam (FreeAlgebra.ι (RatFunc ℚ) s) (famAt n lam nu z) =
      famAt n lam mu (z ≫ ladderRung n s.1 s.2 nu mu h) := by
  funext xi
  by_cases hx : xi = mu
  · subst hx
    rw [famAt_same, ladderRep_ι_apply n lam s _ h, famAt_same]
  · rw [famAt_of_ne n lam hx, ladderRep_ι_apply n lam s _ (sub_add_cancel xi _),
      famAt_of_ne n lam, Limits.zero_comp]
    intro he
    exact hx (by rw [← h, ← he, sub_add_cancel])

open Classical in
/-- The families supported at a bounded weight. -/
def supportedAt (mu : Fin m → ℤ) : Submodule (RatFunc ℚ) (SkewHoweTarget n lam) :=
  if IsBounded n mu then LinearMap.range (famAt n lam mu) else ⊥

/-- A family at an unbounded weight is zero, at a bounded one it is its component. -/
theorem eq_famAt_of_mem {mu : Fin m → ℤ} {f : SkewHoweTarget n lam}
    (hf : f ∈ supportedAt n lam mu) :
    (IsBounded n mu ∧ f = famAt n lam mu (f mu)) ∨ f = 0 := by
  rw [supportedAt] at hf
  split_ifs at hf with hb
  · obtain ⟨z, rfl⟩ := hf
    exact .inl ⟨hb, by rw [famAt_same]⟩
  · exact .inr hf

open Classical in
/-- The identity of a bounded weight as a family. -/
def idFamily : SkewHoweTarget n lam :=
  if IsBounded n lam then famAt n lam lam (𝟙 _) else 0

/-- The identity family is supported at its weight. -/
theorem idFamily_mem : idFamily n lam ∈ supportedAt n lam lam := by
  rw [idFamily, supportedAt]
  split_ifs
  exacts [⟨_, rfl⟩, zero_mem _]

/-- The letters shift the supports by their weights. -/
theorem ladderRep_ι_mem (s : ℤˣ × Fin (m - 1)) (mu : Fin m → ℤ) (f : SkewHoweTarget n lam)
    (hf : f ∈ supportedAt n lam mu) :
    ladderRep n lam (FreeAlgebra.ι (RatFunc ℚ) s) f ∈
      supportedAt n lam (mu + ((s.1 : ℤˣ) : ℤ) • (ReductiveDatum.gl m).root s.2) := by
  rcases eq_famAt_of_mem n lam hf with ⟨-, e⟩ | rfl
  · rw [e, ladderRep_ι_famAt n lam s rfl, supportedAt]
    split_ifs with hb
    · exact ⟨_, rfl⟩
    · rw [ladderRung, ladderPower, dif_neg fun h => hb h.2, Limits.comp_zero, map_zero]
      exact zero_mem _
  · rw [map_zero]
    exact zero_mem _

/-- The exponent of the Serre relation of two nodes. -/
theorem gl_serreExp {i j : Fin (m - 1)} (hij : i ≠ j) :
    (glCartan m).serreExp i j = if (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 then 2 else 1 := by
  have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  simp only [CartanDatum.serreExp, glCartan, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A,
    Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> omega

/-- A product of letters evaluated at a family supported at one weight. -/
theorem ladderRep_ι_ι_famAt (s t : ℤˣ × Fin (m - 1)) {mu nu xi : Fin m → ℤ}
    (h : mu + signedRoot t.1 t.2 = nu) (h' : nu + signedRoot s.1 s.2 = xi)
    (z : weightObj n lam ⟶ weightObj n mu) :
    ladderRep n lam (FreeAlgebra.ι (RatFunc ℚ) s * FreeAlgebra.ι (RatFunc ℚ) t) (famAt n lam mu z) =
      famAt n lam xi (z ≫ ladderRung n t.1 t.2 mu nu h ≫ ladderRung n s.1 s.2 nu xi h') := by
  rw [map_mul, Module.End.mul_apply, ladderRep_ι_famAt n lam t h, ladderRep_ι_famAt n lam s h',
    Category.assoc]

/-- The relations of `U̇ 1_μ` act by zero on the families supported at `μ`. -/
theorem ladderRep_eq_zero {mu : Fin m → ℤ} {f : SkewHoweTarget n lam}
    (hf : f ∈ supportedAt n lam mu) {a : FreeAlgebra (RatFunc ℚ) (ℤˣ × Fin (m - 1))}
    (ha : a ∈ UdotOver.relIdeal (glCartan m) (ReductiveDatum.gl m).root (ReductiveDatum.gl
        m).coroot (RatFunc ℚ) Udot.indeterminate mu) : ladderRep n lam a f = 0 := by
  refine UdotOver.rep_apply_eq_zero_of_mem_relIdeal (C := glCartan m) (ladderRep n lam)
      (supportedAt n lam)
    (ReductiveDatum.gl m).coroot_root (ladderRep_ι_mem n lam) ?_ ?_ ?_ hf ha
  · intro i nu g hg
    rcases eq_famAt_of_mem n lam hg with ⟨hb, e⟩ | rfl
    swap
    · simp
    rw [e, show (glCartan m).d i = 1 from rfl, pow_one]
    rw [map_sub, LinearMap.sub_apply,
      ladderRep_ι_ι_famAt n lam (1, i) (-1, i) (xi := nu) rfl (by simp [signedRoot]),
      ladderRep_ι_ι_famAt n lam (-1, i) (1, i) (xi := nu) rfl (by simp [signedRoot]),
      ← map_sub, ← Preadditive.comp_sub, ladderRung_commutator n hb i _ _ _ _,
      Linear.comp_smul, Category.comp_id, map_smul]
  · intro i j hij nu g hg
    rcases eq_famAt_of_mem n lam hg with ⟨hb, e⟩ | rfl
    swap
    · simp
    rw [e, map_sub, LinearMap.sub_apply,
      ladderRep_ι_ι_famAt n lam (1, i) (-1, j)
        (xi := nu + signedRoot (-1) j + signedRoot 1 i) rfl rfl,
      ladderRep_ι_ι_famAt n lam (-1, j) (1, i)
        (xi := nu + signedRoot (-1) j + signedRoot 1 i) rfl
        (by simp only [add_right_comm]), ← map_sub, ← Preadditive.comp_sub]
    have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · rw [ladderRung_commute_of_lt n hb hlt (e := 1) (e' := -1) (fun _ => rfl), sub_self,
        Limits.comp_zero, map_zero]
      all_goals rfl
    · rw [ladderRung_commute_of_lt n hb hlt (e := -1) (e' := 1) (fun _ => rfl), sub_self,
        Limits.comp_zero, map_zero]
      all_goals first | rfl | simp only [add_right_comm]
  · intro e i j hij nu g hg
    rcases eq_famAt_of_mem n lam hg with ⟨hb, he⟩ | rfl
    swap
    · simp
    have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    rw [he, show (glCartan m).d i = 1 from rfl, pow_one, gl_serreExp hij, qSerre]
    split_ifs with hadj
    · set x := FreeAlgebra.ι (RatFunc ℚ) ((e, i) : ℤˣ × Fin (m - 1))
      set y := FreeAlgebra.ι (RatFunc ℚ) ((e, j) : ℤˣ × Fin (m - 1))
      have hs : ∑ l ∈ Finset.range (2 + 1),
          ((-1 : (RatFunc ℚ)) ^ l * qBinomial Udot.indeterminate 2 l) • (x ^ (2 - l) * y * x ^ l) =
          x * x * y + y * x * x - qInt Udot.indeterminate 2 • (x * y * x) := by
        simp [Finset.sum_range_succ, qBinomial_zero_right, qBinomial_self, pow_two,
          show qBinomial Udot.indeterminate 2 1 = qInt Udot.indeterminate 2 from qBinomial_two_one
              Udot.indeterminate, mul_assoc]
        abel
      rw [hs]
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, map_mul, Module.End.mul_apply]
      set w := signedRoot e i + signedRoot e i + signedRoot e j with hw
      rw [ladderRep_ι_famAt n lam (e, j) (nu := nu) rfl,
        ladderRep_ι_famAt n lam (e, i) (nu := nu + signedRoot e j) rfl,
        ladderRep_ι_famAt n lam (e, i) (nu := nu + signedRoot e j + signedRoot e i)
          (mu := nu + w) (by rw [hw]; abel),
        ladderRep_ι_famAt n lam (e, i) (nu := nu) rfl,
        ladderRep_ι_famAt n lam (e, i) (nu := nu + signedRoot e i) rfl,
        ladderRep_ι_famAt n lam (e, j) (nu := nu + signedRoot e i + signedRoot e i)
          (mu := nu + w) (by rw [hw]; abel),
        ladderRep_ι_famAt n lam (e, j) (nu := nu + signedRoot e i) rfl,
        ladderRep_ι_famAt n lam (e, i) (nu := nu + signedRoot e i + signedRoot e j)
          (mu := nu + w) (by rw [hw]; abel),
        ← map_smul, ← map_add, ← map_sub]
      simp only [Category.assoc, ← Linear.comp_smul, ← Preadditive.comp_add,
        ← Preadditive.comp_sub]
      simp only [Linear.comp_smul]
      rw [ladderRung_serre n hb hadj, Limits.comp_zero, map_zero]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, qBinomial_zero_right,
        qBinomial_self, pow_zero, pow_one, mul_one, one_mul, Nat.sub_self, Nat.sub_zero, zero_add,
        one_smul, neg_smul, ← sub_eq_add_neg]
      rw [map_sub, LinearMap.sub_apply,
        ladderRep_ι_ι_famAt n lam (e, i) (e, j)
          (xi := nu + signedRoot e j + signedRoot e i) rfl rfl,
        ladderRep_ι_ι_famAt n lam (e, j) (e, i)
          (xi := nu + signedRoot e j + signedRoot e i) rfl (by simp only [add_right_comm]),
        ← map_sub, ← Preadditive.comp_sub]
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · rw [← neg_sub, ladderRung_commute_of_lt n hb hlt (fun h => absurd (Or.inl h) hadj),
          sub_self, neg_zero, Limits.comp_zero, map_zero]
        all_goals rfl
      · rw [ladderRung_commute_of_lt n hb hlt (fun h => absurd (Or.inr h) hadj),
          sub_self, Limits.comp_zero, map_zero]
        all_goals first | rfl | simp only [add_right_comm]

/-- A product of letters acts compatibly with composition in front. -/
theorem ladderRep_precomp {mu : Fin m → ℤ} (z : weightObj n lam ⟶ weightObj n mu)
    (a : FreeAlgebra (RatFunc ℚ) (ℤˣ × Fin (m - 1))) :
    ∀ (g : SkewHoweTarget n mu) (nu : Fin m → ℤ),
      ladderRep n lam a (fun xi => z ≫ g xi) nu = z ≫ ladderRep n mu a g nu := by
  induction a using FreeAlgebra.induction with
  | grade0 c =>
    intro g nu
    simp [AlgHom.commutes, Module.algebraMap_end_apply]
  | grade1 s =>
    intro g nu
    rw [ladderRep_ι_apply n lam s _ (sub_add_cancel nu _),
      ladderRep_ι_apply n mu s _ (sub_add_cancel nu _), Category.assoc]
  | mul a b ha hb =>
    intro g nu
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ← ha _ nu]
    exact congrFun (congrArg _ (funext (hb g))) nu
  | add a b ha hb =>
    intro g nu
    simp [map_add, ha g nu, hb g nu]

/-- The value of the functor: evaluation at the identity family. -/
def skewHoweMap (mu : Fin m → ℤ) : GlUdotHom lam mu →ₗ[(RatFunc ℚ)] (weightObj n lam ⟶ weightObj n
    mu) :=
  (LinearMap.proj mu).comp
    ((UdotOver.evalFrom (ladderRep n lam) lam (idFamily n lam)
        (fun _ ha => ladderRep_eq_zero n lam (idFamily_mem n lam) ha)).comp
      (UdotOver.valₗ (glCartan m) (ReductiveDatum.gl m).root (ReductiveDatum.gl m).coroot (RatFunc
          ℚ) Udot.indeterminate lam mu))

/-- The value at the class of a combination of words. -/
theorem skewHoweMap_mk (mu ν : Fin m → ℤ) (hν : lam + ν = mu) (a : UdotOver.wtSpan
    (ReductiveDatum.gl m).root (RatFunc ℚ) ν) :
    skewHoweMap n lam mu (UdotOver.mk (glCartan m) (ReductiveDatum.gl m).root (ReductiveDatum.gl
        m).coroot (RatFunc ℚ) Udot.indeterminate lam mu ν hν a) =
      ladderRep n lam a.1 (idFamily n lam) mu :=
  rfl

/-- The evaluation lands in the families supported at the target. -/
theorem ladderRep_idFamily_mem {mu ν : Fin m → ℤ} (hν : lam + ν = mu)
    {a : FreeAlgebra (RatFunc ℚ) (ℤˣ × Fin (m - 1))} (ha : a ∈ UdotOver.wtSpan (ReductiveDatum.gl
        m).root (RatFunc ℚ) ν) :
    ladderRep n lam a (idFamily n lam) ∈ supportedAt n lam mu := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    have h := UdotOver.rep_word_apply_mem (ladderRep n lam) (supportedAt n lam)
      (ladderRep_ι_mem n lam) w lam _ (idFamily_mem n lam)
    rwa [hw, hν] at h
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c hx

/-- The evaluation maps kill the unbounded weights and respect units, products and generators. -/
theorem skewHoweMap_values (n m : ℕ) :
    (∀ lam mu : Fin m → ℤ, ¬ (IsBounded n lam ∧ IsBounded n mu) → skewHoweMap n lam mu = 0) ∧
      (∀ lam : Fin m → ℤ, IsBounded n lam → skewHoweMap n lam lam (UdotOver.one (glCartan m)
        (ReductiveDatum.gl m).root (ReductiveDatum.gl m).coroot (RatFunc ℚ) Udot.indeterminate
          lam) =
          𝟙 _) ∧
      (∀ (lam mu nu : Fin m → ℤ) (x : GlUdotHom mu nu) (y : GlUdotHom lam mu),
        skewHoweMap n lam nu (UdotOver.comp (glCartan m) (ReductiveDatum.gl m).root
          (ReductiveDatum.gl m).coroot (RatFunc ℚ) Udot.indeterminate lam mu nu x y) =
            skewHoweMap n lam mu y ≫ skewHoweMap n mu nu x) ∧
      ∀ (e : ℤˣ) (i : Fin (m - 1)) (lam mu : Fin m → ℤ) (h : lam + signedRoot e i = mu),
        skewHoweMap n lam mu (glGen e i lam mu h) = ladderRung n e i lam mu h := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lam mu hb
    ext x
    obtain ⟨a, rfl⟩ := UdotOver.mk_surjective _ (ReductiveDatum.gl m).root (ReductiveDatum.gl
        m).coroot (RatFunc ℚ) Udot.indeterminate lam mu (mu - lam) (by abel) x
    rw [skewHoweMap_mk]
    change _ = 0
    by_cases hl : IsBounded n lam
    · have h := ladderRep_idFamily_mem n lam (mu := mu) (by abel) a.2
      rcases eq_famAt_of_mem n lam h with ⟨hm, -⟩ | h0
      · exact absurd ⟨hl, hm⟩ hb
      · rw [h0]; rfl
    · simp [idFamily, hl]
  · intro lam hl
    rw [UdotOver.one_eq_mk, skewHoweMap_mk, map_one, Module.End.one_apply, idFamily, if_pos hl,
      famAt_same]
  · intro lam mu nu x y
    obtain ⟨a, rfl⟩ := UdotOver.mk_surjective _ (ReductiveDatum.gl m).root (ReductiveDatum.gl
        m).coroot (RatFunc ℚ) Udot.indeterminate mu nu (nu - mu) (by abel) x
    obtain ⟨b, rfl⟩ := UdotOver.mk_surjective _ (ReductiveDatum.gl m).root (ReductiveDatum.gl
        m).coroot (RatFunc ℚ) Udot.indeterminate lam mu (mu - lam) (by abel) y
    rw [UdotOver.comp_mk, skewHoweMap_mk, skewHoweMap_mk, skewHoweMap_mk, map_mul,
      Module.End.mul_apply]
    have h := ladderRep_idFamily_mem n lam (mu := mu) (by abel) b.2
    rcases eq_famAt_of_mem n lam h with ⟨hm, he⟩ | h0
    · rw [← ladderRep_precomp n lam _ a.1 (idFamily n mu) nu]
      conv_lhs => rw [he]
      refine congrFun (congrArg (ladderRep n lam a.1) (funext fun xi => ?_)) nu
      rw [show idFamily n mu = famAt n mu mu (𝟙 _) from if_pos hm]
      by_cases hx : xi = mu
      · subst hx
        rw [famAt_same, famAt_same, Category.comp_id]
      · rw [famAt_of_ne n lam hx, famAt_of_ne n mu hx, Limits.comp_zero]
    · rw [h0, map_zero, Pi.zero_apply, Pi.zero_apply, Limits.zero_comp]
  · intro e i lam mu h
    rw [show glGen e i lam mu h = UdotOver.mk (glCartan m) (ReductiveDatum.gl m).root
        (ReductiveDatum.gl m).coroot (RatFunc ℚ) Udot.indeterminate lam mu
      (Udot.wtDiv (ReductiveDatum.gl m).root [(e, i, 1)]) (by simpa [Udot.wtDiv] using h)
      ⟨_, UdotOver.divWordFree_mem_wtSpan (glCartan m) (ReductiveDatum.gl m).root (RatFunc ℚ)
          Udot.indeterminate [(e, i, 1)]⟩ from rfl,
      skewHoweMap_mk]
    simp only [UdotOver.divWordFree_singleton, dividedPower_one]
    by_cases hl : IsBounded n lam
    · rw [idFamily, if_pos hl, ladderRep_ι_famAt n lam (e, i) h, famAt_same, Category.id_comp]
    · rw [idFamily, if_neg hl, map_zero, ladderRung, ladderPower, dif_neg fun hb => hl hb.1]
      rfl

/-- The skew Howe functor from `U̇_q(gl_m)` to `SL_n` webs exists. -/
theorem nonempty_skewHoweFunctor (n m : ℕ) : Nonempty (SkewHoweFunctor n m) :=
  let ⟨h0, h1, hc, hg⟩ := skewHoweMap_values n m
  ⟨⟨fun lam mu => skewHoweMap n lam mu, h0, h1, hc, fun r => map_glPower _ h0 h1 hc hg r⟩⟩

end

end FoamCat
