import Canon.InfinityCat.DeltaEndpoint
import Canon.Lemmas.InfinityCat.TruthValuesBim
import Canon.Lemmas.InfinityCat.TruthValuesChains

/-!
# Bimodules in the truth values

In the truth values, with disjunction as tensor product, an algebra is a truth value, and a
bimodule for the truth values `P` and `Q` is a truth value `R` that both imply: the left action
is `P ∨ R → R` and the right action is `R ∨ Q → R`.  We construct the algebra over the simplices
of the interval with the values `P`, `R`, `Q` at the three kinds of cells and show that there
are no others.

## Main results

* `InfinityCat.PropFam.bimodPred`: the predicate on the boxes of the interval of `P`, `R`, `Q`.
* `InfinityCat.PropFam.bimodAlg`: the bimodule of three truth values.
* `InfinityCat.PropFam.endpoint_comp_boxAlg`: restriction to an end of the interval.
* `InfinityCat.PropFam.exists_eq_bimodAlg`: every bimodule is one of these.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace PropFam

/-- The three kinds of boxes of the interval: at the end `0`, at the end `1`, or crossing. -/
theorem box_interval_cases (ξ : DeltaN.corolla.{u} 1 ⟶ DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌) :
    (DeltaN.lo.{u} ξ = (0 : Fin 2) ∧ DeltaN.hi.{u} ξ = (0 : Fin 2)) ∨
      (DeltaN.lo.{u} ξ = (0 : Fin 2) ∧ DeltaN.hi.{u} ξ = (1 : Fin 2)) ∨
      (DeltaN.lo.{u} ξ = (1 : Fin 2) ∧ DeltaN.hi.{u} ξ = (1 : Fin 2)) := by
  have key : ∀ a b : Fin 2, a ≤ b → (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1) := by
    decide
  exact key _ _ (DeltaN.lo_le_hi ξ)

/-- The predicate on the boxes of the interval with the value `P` at the end `0`, `Q` at the
end `1` and `R` across. -/
def bimodPred (P R Q : Prop) (ξ : DeltaN.corolla.{u} 1 ⟶ DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌) :
    Prop :=
  if (DeltaN.hi.{u} ξ : ℕ) = 0 then P else if (DeltaN.lo.{u} ξ : ℕ) = 1 then Q else R

/-- The value of the predicate of `P`, `R`, `Q` at the end `0`. -/
theorem bimodPred_zero {P R Q : Prop}
    {ξ : DeltaN.corolla.{u} 1 ⟶ DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌}
    (b : DeltaN.hi.{u} ξ = (0 : Fin 2)) : bimodPred.{u} P R Q ξ = P :=
  if_pos (congrArg Fin.val b)

/-- The value of the predicate of `P`, `R`, `Q` at the crossing cell. -/
theorem bimodPred_cross {P R Q : Prop}
    {ξ : DeltaN.corolla.{u} 1 ⟶ DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌}
    (a : DeltaN.lo.{u} ξ = (0 : Fin 2)) (b : DeltaN.hi.{u} ξ = (1 : Fin 2)) :
    bimodPred.{u} P R Q ξ = R := by
  unfold bimodPred
  rw [show (DeltaN.hi.{u} ξ : ℕ) = 1 from congrArg Fin.val b,
    show (DeltaN.lo.{u} ξ : ℕ) = 0 from congrArg Fin.val a]
  simp

/-- The value of the predicate of `P`, `R`, `Q` at the end `1`. -/
theorem bimodPred_one {P R Q : Prop}
    {ξ : DeltaN.corolla.{u} 1 ⟶ DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌}
    (a : DeltaN.lo.{u} ξ = (1 : Fin 2)) (b : DeltaN.hi.{u} ξ = (1 : Fin 2)) :
    bimodPred.{u} P R Q ξ = Q := by
  unfold bimodPred
  rw [show (DeltaN.hi.{u} ξ : ℕ) = 1 from congrArg Fin.val b,
    show (DeltaN.lo.{u} ξ : ℕ) = 1 from congrArg Fin.val a]
  simp

/-- The predicate of `P`, `R`, `Q` is monotone when `P` and `Q` imply `R`. -/
theorem bimodPred_mono {P R Q : Prop} (hP : P → R) (hQ : Q → R)
    (ξ ξ' : DeltaN.corolla.{u} 1 ⟶ DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌) (h : DeltaN.BoxLE ξ ξ') :
    bimodPred.{u} P R Q ξ → bimodPred.{u} P R Q ξ' := by
  have h1 : DeltaN.lo.{u} ξ' ≤ DeltaN.lo.{u} ξ := (h 0).1
  have h2 : DeltaN.hi.{u} ξ ≤ DeltaN.hi.{u} ξ' := (h 0).2
  rcases box_interval_cases ξ with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases box_interval_cases ξ' with ⟨a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩ <;>
    rw [a, a'] at h1 <;> rw [b, b'] at h2
  · rw [bimodPred_zero b, bimodPred_zero b']; exact id
  · rw [bimodPred_zero b, bimodPred_cross a' b']; exact hP
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
  · rw [bimodPred_cross a b, bimodPred_cross a' b']; exact id
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
  · rw [bimodPred_one a b, bimodPred_cross a' b']; exact hQ
  · rw [bimodPred_one a b, bimodPred_one a' b']; exact id

variable {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} 1}
  (sq : IsPullback t p proj.{u} (NDelta.cut.{u} 1))

/-- The bimodule with underlying truth value `R` for two truth values `P` and `Q` implying
it. -/
noncomputable def bimodAlg {P R Q : Prop} (hP : P → R) (hQ : Q → R) :
    NDelta.over.{u} (fun _ : Fin 1 => ⦋1⦌) ⟶ C :=
  boxAlg sq (fun _ : Fin 1 => ⦋1⦌) (bimodPred.{u} P R Q) (bimodPred_mono hP hQ)

/-- Restricting the algebra of a predicate to an end of the interval gives the algebra at the
value of the predicate at that end. -/
theorem endpoint_comp_boxAlg (i : Fin 2)
    (Pval : (DeltaN.corolla.{u} 1 ⟶ DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌) → Prop)
    (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ') :
    NDelta.endpoint.{u} i ≫ boxAlg sq _ Pval hmono =
      constAlg sq (Pval (DeltaN.box.{u} (I := fun _ : Fin 1 => ⦋1⦌) i i le_rfl)) := by
  refine pull_hom_ext (Φ := DeltaN.cut 1) sq ?_ fun k => ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (NDelta.endpoint.{u} i ≫ ·)
      (pullMap_comp_snd (Φ := DeltaN.cut 1) sq _ _ _)).trans ?_)
    exact (rfl : _ = 𝟙 (NDelta.{u} 1)).trans (constAlg_comp sq _).symm
  · obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective k
    refine (congrArg ((boxAlg sq _ Pval hmono).app _)
      (nerveMap_app_mk₀ (DeltaN.endpointFunctor.{u} i).op x)).trans ?_
    refine (pullMap_app_mk₀ (Φ := DeltaN.cut 1) sq _ _ _ _).trans ?_
    refine Eq.trans ?_ (constAlg_app sq _ x).symm
    exact congrArg (pullVertex (Φ := DeltaN.cut 1) sq x) (funext fun a => congrArg Pval
      (DeltaN.hom_ext_lo_hi rfl rfl))

/-- The bimodule of `P`, `R`, `Q` restricts to `P` at the end `0`. -/
theorem endpoint_zero_comp_bimodAlg {P R Q : Prop} (hP : P → R) (hQ : Q → R) :
    NDelta.endpoint.{u} 0 ≫ bimodAlg sq hP hQ = constAlg sq P :=
  (endpoint_comp_boxAlg sq 0 _ _).trans
    (congrArg (constAlg sq) (bimodPred_zero (DeltaN.hi_box.{u} _ _ _)))

/-- The bimodule of `P`, `R`, `Q` restricts to `Q` at the end `1`. -/
theorem endpoint_one_comp_bimodAlg {P R Q : Prop} (hP : P → R) (hQ : Q → R) :
    NDelta.endpoint.{u} 1 ≫ bimodAlg sq hP hQ = constAlg sq Q :=
  (endpoint_comp_boxAlg sq 1 _ _).trans
    (congrArg (constAlg sq) (bimodPred_one (DeltaN.lo_box.{u} _ _ _) (DeltaN.hi_box.{u} _ _ _)))

/-- The bimodule of `P`, `R`, `Q` determines `R`. -/
theorem bimodAlg_injective {P R R' Q : Prop} {hP : P → R} {hQ : Q → R} {hP' : P → R'}
    {hQ' : Q → R'} (h : bimodAlg sq hP hQ = bimodAlg sq hP' hQ') : R = R' := by
  have := congrFun (boxAlg_injective sq _ h)
    (DeltaN.box.{u} (I := fun _ : Fin 1 => ⦋1⦌) 0 1 (Fin.zero_le _))
  rwa [bimodPred_cross (DeltaN.lo_box.{u} _ _ _) (DeltaN.hi_box.{u} _ _ _),
    bimodPred_cross (DeltaN.lo_box.{u} _ _ _) (DeltaN.hi_box.{u} _ _ _)] at this

/-- Equal predicates have the same algebra. -/
theorem boxAlg_congr
    {A B : (DeltaN.corolla.{u} 1 ⟶ DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌) → Prop}
    (hA : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → A ξ → A ξ') (hB : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → B ξ → B ξ')
    (h : A = B) : boxAlg sq _ A hA = boxAlg sq _ B hB := by
  subst h
  rfl

/-- Every algebra over the simplices of the interval with the ends `P` and `Q` is the bimodule
of a truth value implied by both. -/
theorem exists_eq_bimodAlg {P Q : Prop} (M : NDelta.over.{u} (fun _ : Fin 1 => ⦋1⦌) ⟶ C)
    (hM : IsDeltaAlg (NDelta.overProj.{u} fun _ : Fin 1 => ⦋1⦌) p M)
    (h0 : NDelta.endpoint.{u} 0 ≫ M = constAlg sq P)
    (h1 : NDelta.endpoint.{u} 1 ≫ M = constAlg sq Q) :
    ∃ (R : Prop) (hP : P → R) (hQ : Q → R), M = bimodAlg sq hP hQ := by
  obtain ⟨Pval, hmono, rfl⟩ := exists_eq_boxAlg sq M hM
  rw [endpoint_comp_boxAlg] at h0 h1
  obtain rfl := constAlg_injective sq h0
  obtain rfl := constAlg_injective sq h1
  refine ⟨Pval (DeltaN.box.{u} (I := fun _ : Fin 1 => ⦋1⦌) 0 1 (Fin.zero_le _)),
    hmono _ _ (fun k => ?_), hmono _ _ (fun k => ?_), ?_⟩
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    exact ⟨le_rfl, Fin.zero_le _⟩
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    exact ⟨Fin.zero_le _, le_rfl⟩
  · refine boxAlg_congr sq _ _ (funext fun ξ => ?_)
    rcases box_interval_cases ξ with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact (congrArg Pval (DeltaN.hom_ext_lo_hi a b)).trans (bimodPred_zero b).symm
    · exact (congrArg Pval (DeltaN.hom_ext_lo_hi a b)).trans (bimodPred_cross a b).symm
    · exact (congrArg Pval (DeltaN.hom_ext_lo_hi a b)).trans (bimodPred_one a b).symm

/-- The map of bimodules from `R` to a truth value `R'` that it implies. -/
noncomputable def bimodChain {P R R' Q : Prop} (hP : P → R) (hQ : Q → R) (h : R → R') :
    NDelta.over.{u} (fun _ : Fin 1 => ⦋1⦌) ⊗ (Δ[1] : SSet.{u}) ⟶ C :=
  chainMap sq _ ![bimodPred.{u} P R Q, bimodPred.{u} P R' Q]
    (Fin.forall_fin_two.2 ⟨bimodPred_mono hP hQ, bimodPred_mono (h ∘ hP) (h ∘ hQ)⟩)
    (fun r r' hr ξ => by
      fin_cases r <;> fin_cases r'
      · exact id
      · rcases box_interval_cases ξ with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · change bimodPred.{u} P R Q ξ → bimodPred.{u} P R' Q ξ
          rw [bimodPred_zero b, bimodPred_zero b]; exact id
        · change bimodPred.{u} P R Q ξ → bimodPred.{u} P R' Q ξ
          rw [bimodPred_cross a b, bimodPred_cross a b]; exact h
        · change bimodPred.{u} P R Q ξ → bimodPred.{u} P R' Q ξ
          rw [bimodPred_one a b, bimodPred_one a b]; exact id
      · exact absurd hr (by decide)
      · exact id)

/-- Restricted to an end of the interval, the map of bimodules is constant. -/
theorem endpoint_whiskerRight_comp_bimodChain {P R R' Q : Prop} (hP : P → R) (hQ : Q → R)
    (h : R → R') (i : Fin 2) :
    NDelta.endpoint.{u} i ▷ Δ[1] ≫ bimodChain sq hP hQ h =
      fst _ _ ≫ constAlg sq (if i = 0 then P else Q) := by
  refine pull_hom_ext (Φ := DeltaN.cut 1) sq ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (NDelta.endpoint.{u} i ▷ Δ[1] ≫ ·)
      (chainMap_comp sq _ _ _ _)).trans ?_)
    refine Eq.trans ?_ (((Category.assoc _ _ _).trans
      ((congrArg (fst _ _ ≫ ·) (constAlg_comp sq _)).trans (Category.comp_id _))).symm)
    exact (whiskerRight_fst_assoc _ _ _).trans rfl
  · rintro ⟨x, v⟩
    obtain ⟨r, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have e : ((x, stdSimplex.obj₀Equiv.symm r) : (NDelta.{u} 1 ⊗ (Δ[1] : SSet.{u})) _⦋0⦌) =
        (CartesianMonoidalCategory.lift (𝟙 (NDelta.{u} 1))
          (SSet.const (stdSimplex.obj₀Equiv.symm r))).app _ x :=
      Prod.ext rfl (const_app_vertex _ x).symm
    have h2 : CartesianMonoidalCategory.lift (𝟙 (NDelta.{u} 1))
          (SSet.const (stdSimplex.obj₀Equiv.symm r)) ≫
        NDelta.endpoint.{u} i ▷ Δ[1] ≫ bimodChain sq hP hQ h =
        constAlg sq (if i = 0 then P else Q) := by
      have h3 : CartesianMonoidalCategory.lift (𝟙 (NDelta.{u} 1))
          (SSet.const (stdSimplex.obj₀Equiv.symm r)) ≫
          NDelta.endpoint.{u} i ▷ Δ[1] = NDelta.endpoint.{u} i ≫
            CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm r)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [← Category.assoc, h3, Category.assoc, bimodChain, lift_const_comp_chainMap,
        endpoint_comp_boxAlg]
      refine congrArg (constAlg sq) ?_
      have key : ∀ (i : Fin 2) (S : Prop), bimodPred.{u} P S Q
          (DeltaN.box.{u} (I := fun _ : Fin 1 => ⦋1⦌) i i le_rfl) = if i = 0 then P else Q :=
        Fin.forall_fin_two.2 ⟨fun _ => (bimodPred_zero (DeltaN.hi_box.{u} _ _ _)).trans
            (if_pos rfl).symm, fun _ =>
          (bimodPred_one (DeltaN.lo_box.{u} _ _ _) (DeltaN.hi_box.{u} _ _ _)).trans
            (if_neg (by decide)).symm⟩
      revert r
      exact fun r => by fin_cases r <;> intros <;> exact key i _
    rw [e]
    refine (congrArg (fun A : NDelta.{u} 1 ⟶ C => A.app (op ⦋0⦌) x) h2).trans ?_
    exact congrArg ((constAlg sq (if i = 0 then P else Q)).app _) rfl

end PropFam

end InfinityCat
