import Canon.Lemmas.Cluster.LaurentPhenomenon.Semifield
import Canon.Published.Cluster.MutationPath

/-!
# Sequences of mutations, for two kinds of seed

The proof of the Laurent phenomenon works with seeds `Cluster.LaurentPhenomenon.Seed`, which have
frozen labels, coefficients in an abelian group with a rule for the exchange coefficients, and
arbitrary non-zero variables.  The seeds `Cluster.SemifieldSeed` of Fomin and Zelevinsky are those
without frozen labels whose coefficients follow the rule of a semifield and whose variables are
free generators of the ambient field (`exists_toPattern_eq_iff`).  For them the steps of the
first kind of seed are the mutations of the second kind, and the sequences of mutations are the
same.

## Main definitions and results

* `Published.Links.Cluster.Path.toPattern`: a seed with coefficients in a semifield, as a seed of
  the first kind.
* `Published.Links.Cluster.Path.isStep_toPattern_iff`: the mutations correspond.
* `Published.Links.Cluster.Path.path_toPattern_iff`: the sequences of mutations correspond.
-/

namespace Published.Links.Cluster.Path

open _root_.Cluster _root_.Cluster.LaurentPhenomenon ClusterAlgebra AddMonoidAlgebra

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {ι : Type*}

/-- A seed with coefficients in a semifield, as a seed without frozen labels: its coefficients are
the same, its columns are those of the exchange matrix, and its variables are the cluster. -/
noncomputable def toPattern (S : SemifieldSeed P F ι) : Seed ι PEmpty P F where
  D := ⟨S.y, fun j => Sum.elim (fun i => S.B i j) PEmpty.elim⟩
  X := Sum.elim (fun i => Units.mk0 (S.x i) (S.algebraicIndependent.ne_zero i)) PEmpty.elim

/-- A seed is determined by the translated seed. -/
theorem toPattern_injective : Function.Injective (toPattern : SemifieldSeed P F ι → _) := by
  intro S T h
  have hD : (toPattern S).D = (toPattern T).D := congrArg Seed.D h
  have hX : (toPattern S).X = (toPattern T).X := congrArg Seed.X h
  refine SemifieldSeed.ext ?_ (congrArg Data.y hD) ?_
  · funext i
    exact congrArg Units.val (congrFun hX (Sum.inl i))
  · ext i j
    exact congrFun (congrFun (congrArg Data.col hD) j) (Sum.inl i)

/-- The translated seeds are the seeds without frozen labels whose variables are algebraically
independent and generate the field over the group ring of the coefficients, and whose columns
form a skew-symmetrizable matrix. -/
theorem exists_toPattern_eq_iff (T : Seed ι PEmpty P F) : (∃ S, toPattern S = T) ↔
    AlgebraicIndependent (MonoidAlgebra ℤ P) (fun i => (T.X (Sum.inl i) : F)) ∧
      Subfield.closure (Set.range (algebraMap (MonoidAlgebra ℤ P) F) ∪
        Set.range fun i => (T.X (Sum.inl i) : F)) = ⊤ ∧
      (Matrix.of fun i j => T.D.col j (Sum.inl i)).IsSkewSymmetrizable := by
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨S.algebraicIndependent, S.generates, S.skewSymmetrizable⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨_, T.D.y, Matrix.of fun i j => T.D.col j (Sum.inl i), h1, h2, h3⟩, ?_⟩
    obtain ⟨⟨y, col⟩, X⟩ := T
    have e1 : (fun j => Sum.elim (fun i => col j (Sum.inl i)) PEmpty.elim) = col := by
      funext j l
      rcases l with l | l
      exacts [rfl, l.elim]
    have e2 : (Sum.elim (fun i => Units.mk0 (X (Sum.inl i) : F) (Units.ne_zero _)) PEmpty.elim :
        ι ⊕ PEmpty → Fˣ) = X := by
      funext l
      rcases l with l | l
      exacts [Units.ext rfl, l.elim]
    exact (congrArg₂ (fun c X => (⟨⟨y, c⟩, X⟩ : Seed ι PEmpty P F)) e1 e2 :)

variable [Fintype ι]

/-- The value of a monomial at a translated seed. -/
theorem ev_toPattern (S : SemifieldSeed P F ι) (g : ι ⊕ PEmpty → ℤ) (a : MonoidAlgebra ℤ P) :
    (toPattern S).ev (algebraMap (MonoidAlgebra ℤ P) F) (single g a) =
      algebraMap (MonoidAlgebra ℤ P) F a * ∏ i, S.x i ^ g (Sum.inl i) := by
  rw [Seed.ev_single]
  simp [toPattern]

variable [DecidableEq ι]

/-- The mutated seed is a mutation of the translated seed. -/
theorem isStep_toPattern_mutate (S : SemifieldSeed P F ι) (k : ι) :
    (toPattern S).IsStep (SemifieldSeed.semifieldRule P) (algebraMap (MonoidAlgebra ℤ P) F) k
      (toPattern (S.mutate k)) where
  data := by
    refine Data.ext rfl ?_
    funext j l
    rcases l with l | l
    · show matrixMutation id S.B k l j = mutCol _ k j (Sum.inl l)
      simp only [matrixMutation, Matrix.of_apply, id_eq, mutCol, Sum.inl.injEq, toPattern,
        Sum.elim_inl]
      by_cases hj : j = k
      · simp [hj]
      · by_cases hl : l = k
        · simp [hl, hj]
        · rw [if_neg hj, if_neg hl, if_neg (by tauto), abs_mul_add_mul_abs_ediv_two_eq]
    · exact l.elim
  others l hl := by
    rcases l with l | l
    · exact Units.ext (Function.update_of_ne (fun h => hl (congrArg _ h)) _ _)
    · exact l.elim
  new := by
    have h1 : ((toPattern (S.mutate k)).X (Sum.inl k) : F) = S.exchangeVariable k :=
      Function.update_self _ _ _
    rw [h1, newVar, binom, map_mul, map_add, ev_toPattern, ev_toPattern,
      Seed.ev_single_neg_single]
    have hc : ∀ q : P, algebraMap (MonoidAlgebra ℤ P) F
        (((SemifieldSeed.semifieldRule P).ψ q : (MonoidAlgebra ℤ P)ˣ) : MonoidAlgebra ℤ P) =
          SemifieldSeed.coeff q := fun q => rfl
    have hne : (SemifieldSeed.coeff (S.y k + 1) : F) ≠ 0 :=
      ((Group.isUnit _).map SemifieldSeed.coeff).ne_zero
    have hinv : (SemifieldSeed.coeff (S.y k + 1)⁻¹ : F) = (SemifieldSeed.coeff (S.y k + 1))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])
    have hpow : ∀ (x : F) (z : ℤ), x ^ max z 0 = x ^ z.toNat := fun x z => by
      rw [← zpow_natCast, Int.toNat_eq_max]
    have hx := S.algebraicIndependent.ne_zero k
    show _ = (algebraMap (MonoidAlgebra ℤ P) F (((SemifieldSeed.semifieldRule P).ψ
          (S.y k * (S.y k + 1)⁻¹) : (MonoidAlgebra ℤ P)ˣ) : MonoidAlgebra ℤ P) *
        ∏ i, S.x i ^ max (S.B i k) 0 + algebraMap (MonoidAlgebra ℤ P) F
          (((SemifieldSeed.semifieldRule P).ψ (S.y k + 1)⁻¹ : (MonoidAlgebra ℤ P)ˣ) :
            MonoidAlgebra ℤ P) * ∏ i, S.x i ^ max (-S.B i k) 0) * (S.x k)⁻¹
    rw [hc, hc, map_mul SemifieldSeed.coeff, hinv]
    simp only [hpow, SemifieldSeed.exchangeVariable]
    field_simp

/-- The only mutation of the translated seed at a label is the translation of the mutated seed. -/
theorem isStep_toPattern_iff (S : SemifieldSeed P F ι) (k : ι) (T : Seed ι PEmpty P F) :
    (toPattern S).IsStep (SemifieldSeed.semifieldRule P) (algebraMap (MonoidAlgebra ℤ P) F) k T ↔
      T = toPattern (S.mutate k) :=
  ⟨fun h => h.unique (isStep_toPattern_mutate S k), fun h => h ▸ isStep_toPattern_mutate S k⟩

/-- A sequence of mutations of the translated seed leads exactly to the translation of the seed to
which the same sequence leads. -/
theorem path_toPattern_iff_exists (w : List ι) (S : SemifieldSeed P F ι) (T : Seed ι PEmpty P F) :
    LaurentPhenomenon.Path (SemifieldSeed.semifieldRule P) (algebraMap (MonoidAlgebra ℤ P) F) w
      (toPattern S) T ↔ ∃ S', Published.Cluster.IsMutationPath S w S' ∧ T = toPattern S' := by
  induction w generalizing S with
  | nil => exact ⟨fun h => ⟨S, rfl, h⟩, fun ⟨S', h, hT⟩ => hT.trans (congrArg toPattern h)⟩
  | cons k w ih =>
    simp only [LaurentPhenomenon.Path, isStep_toPattern_iff, exists_eq_left, ih]
    rfl

/-- **Sequences of mutations.**  `Cluster.LaurentPhenomenon.Path`, for the rule of a semifield and
no frozen labels, is `Published.Cluster.IsMutationPath`: a sequence of labels leads from one seed
to another by mutations of the first kind of seed exactly when it does so by the mutations of
seeds with coefficients in the semifield. -/
theorem path_toPattern_iff (w : List ι) (S S' : SemifieldSeed P F ι) :
    LaurentPhenomenon.Path (SemifieldSeed.semifieldRule P) (algebraMap (MonoidAlgebra ℤ P) F) w
      (toPattern S) (toPattern S') ↔ Published.Cluster.IsMutationPath S w S' := by
  rw [path_toPattern_iff_exists]
  exact ⟨fun ⟨T, h, e⟩ => toPattern_injective e ▸ h, fun h => ⟨S', h, rfl⟩⟩

end Published.Links.Cluster.Path
