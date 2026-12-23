import Canon.Lemmas.FreeFermion.Commute
import Canon.Lemmas.FreeFermion.Double

/-!
# Doubled data and the loop

Two anticommuting involutions are two generators in succession. The localizers of the loops of a
doubled pair are the doubled localizers.
-/

namespace FreeFermion

open Matrix Finset Filter Topology
open scoped Kronecker

variable {G : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)} {Y : Set X}
  {e : G.ι → ℤˣ}

/-- The two involutions of doubled data as two successive generators: the outer one exchanges with
an old generator by `c e`, the inner one by `c e φ`. -/
def dblExt (G : Symm) (e : G.ι → ℤˣ) :
    Change (G.dbl fun i => G.c i * e i) ((G.ext (G.refl e)).ext (extSign (G.refl e) e)) :=
  Change.relabel (fun k => k.elim (Sum.inr true) fun k => k.elim (Sum.inr false) Sum.inl)
    (by rintro (_ | _ | _) <;> rfl) (by rintro (_ | _ | _) <;> rfl)
    (by
      rintro (_ | _ | i) (_ | _ | l) <;>
        first | rfl | exact mul_assoc _ _ _)

/-- The successive generators as doubled data. -/
def extDbl (G : Symm) (e : G.ι → ℤˣ) :
    Change ((G.ext (G.refl e)).ext (extSign (G.refl e) e)) (G.dbl fun i => G.c i * e i) :=
  Change.relabel (Sum.elim (fun i => some (some i)) fun b => bif b then none else some none)
    (by rintro (_ | _ | _) <;> rfl) (by rintro (_ | _ | _) <;> rfl)
    (by
      rintro (i | _ | _) (l | _ | _) <;>
        first | rfl | exact (mul_assoc _ _ _).symm)

/-- The renaming respects the actions. -/
lemma respects_dblExt (τ : G.ι → C(X, X)) (e : G.ι → ℤˣ) :
    (dblExt G e).Respects (dblAct (fun i => G.c i * e i) τ)
      (extAct (extSign (G.refl e) e) (extAct (G.refl e) τ)) :=
  Change.respects_relabel _ _ _ _ (by rintro (_ | _ | _) <;> rfl)
    (by rintro (_ | _ | _) x <;> rfl)

/-- The inverse renaming respects the actions. -/
lemma respects_extDbl (τ : G.ι → C(X, X)) (e : G.ι → ℤˣ) :
    (extDbl G e).Respects (extAct (extSign (G.refl e) e) (extAct (G.refl e) τ))
      (dblAct (fun i => G.c i * e i) τ) :=
  Change.respects_relabel _ _ _ _ (by rintro (_ | _ | _) <;> rfl)
    (by rintro (_ | _ | _) x <;> rfl)

/-- Phases as phases for two generators more. -/
noncomputable def addTwo (G : Symm) (τ : G.ι → C(X, X)) (e : G.ι → ℤˣ) (Y : Set X) :
    Phases G τ Y ≃+
      Phases ((G.ext (G.refl e)).ext (extSign (G.refl e) e))
        (extAct (extSign (G.refl e) e) (extAct (G.refl e) τ)) Y :=
  (Morita.equiv _).symm.trans
    (Change.equiv (dblExt G e) (extDbl G e) (respects_dblExt τ e) (respects_extDbl τ e)
      (fun R i => by rcases i with _ | _ | _ <;> rfl)
      (fun R i => by rcases i with _ | _ | _ <;> rfl))

/-- Two generators more, on a class. -/
lemma addTwo_cls {n : Type} [Fintype n] [DecidableEq n] (d : Data G τ Y n) :
    addTwo G τ e Y (Phases.cls d) =
      Phases.cls ((dblExt G e).data (respects_dblExt τ e)
        (Morita.dblData (fun i => G.c i * e i) d)) := by
  show (dblExt G e).push (respects_dblExt τ e) (Morita.double _ (Phases.cls d)) = _
  rw [Morita.double_cls, Change.push_cls]

/-- The exchange signs of the doubling of localizers. -/
def loopSign (G : Symm) (e : G.ι → ℤˣ) : (G.ext e).ι → ℤˣ :=
  fun k => k.elim (-1) fun i => G.c i * e i

/-- The generators of the doubled localizers. -/
def loopExt (G : Symm) (e : G.ι → ℤˣ) :
    Change ((G.ext e).dbl (loopSign G e))
      (((G.ext (G.refl e)).ext (extSign (G.refl e) e)).ext
        (extSign (extSign (G.refl e) e) (extSign (G.refl e) e))) :=
  Change.relabel
    (fun k => k.elim (Sum.inl none) fun k => k.elim (Sum.inr true) fun k =>
      k.elim (Sum.inr false) fun i => Sum.inl (some i))
    (by rintro (_ | _ | _ | _) <;> rfl) (by rintro (_ | _ | _ | _) <;> rfl)
    (by
      rintro (_ | _ | _ | i) (_ | _ | _ | l) <;>
        first | rfl | exact mul_assoc _ _ _)

/-- The renaming respects the actions. -/
lemma respects_loopExt (τ : G.ι → C(X, X)) (e : G.ι → ℤˣ) :
    (loopExt G e).Respects (dblAct (loopSign G e) (extAct e τ))
      (extAct (extSign (extSign (G.refl e) e) (extSign (G.refl e) e))
        (extAct (extSign (G.refl e) e) (extAct (G.refl e) τ))) :=
  Change.respects_relabel _ _ _ _ (by rintro (_ | _ | _ | _) <;> rfl)
    (by rintro (_ | _ | _ | _) x <;> rfl)

/-- The identity as a map to the suspension action of doubly extended data. -/
lemma isMap_suspExtTwo (τ : G.ι → C(X, X)) (e : G.ι → ℤˣ) (Y : Set X) :
    Data.IsMap
      (suspAct (extAct (extSign (G.refl e) e) (extAct (G.refl e) τ))
        (extSign (extSign (G.refl e) e) (extSign (G.refl e) e))) (suspSet Y)
      (extAct (extSign (G.refl e) e) (extAct (G.refl e) (suspAct τ e))) (suspSet Y)
      (ContinuousMap.id _) := by
  refine ⟨fun i p => ?_, fun _ h => h⟩
  rcases i with _ | _ | i
  · exact (extAct_suspAct _ _ _ none p).symm
  · refine Prod.ext rfl (Subtype.ext ?_)
    show (((1 : ℤˣ) : ℤ) : ℝ) * (p.2 : ℝ) = (p.2 : ℝ)
    simp
  · rfl

/-- The signs carrying the doubled localizer to the localizer of doubled data. -/
def loopDoubleSign (n : Type) (M : ℕ) :
    ((n × Site M) ⊕ (n × Site M)) ⊕ ((n × Site M) ⊕ (n × Site M)) → ℂ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) fun _ => -1)

variable {n : Type} [Fintype n] [DecidableEq n] {M : ℕ}

/-- The signs intertwine the representations. -/
lemma loopDoubleSign_rep (R : Rep G n) (e : G.ι → ℤˣ)
    (g : (((G.ext (G.refl e)).ext (extSign (G.refl e) e)).ext
      (extSign (extSign (G.refl e) e) (extSign (G.refl e) e))).ι) :
    diagonal (loopDoubleSign n M) *
        ((loopExt G e).rep (Morita.dblRep (loopSign G e) ((R.onSites e M).double e))).U g =
      ((((((dblExt G e).rep (Morita.dblRep (fun i => G.c i * e i) R)).onSites
          (extSign (extSign (G.refl e) e) (extSign (G.refl e) e)) M).double
          (extSign (extSign (G.refl e) e) (extSign (G.refl e) e))).U g).submatrix
            (locSumEquiv n n M) (locSumEquiv n n M)) * diagonal (loopDoubleSign n M) := by
  have key : ∀ (A : Matrix (((n × Site M) ⊕ (n × Site M)) ⊕ ((n × Site M) ⊕ (n × Site M)))
        (((n × Site M) ⊕ (n × Site M)) ⊕ ((n × Site M) ⊕ (n × Site M))) ℂ)
      (B : Matrix (((n ⊕ n) × Site M) ⊕ ((n ⊕ n) × Site M))
        (((n ⊕ n) × Site M) ⊕ ((n ⊕ n) × Site M)) ℂ),
      (∀ p q, loopDoubleSign n M p * A p q =
        B (locSumEquiv n n M p) (locSumEquiv n n M q) * loopDoubleSign n M q) →
      diagonal (loopDoubleSign n M) * A =
        B.submatrix (locSumEquiv n n M) (locSumEquiv n n M) * diagonal (loopDoubleSign n M) :=
    fun A B h => by ext p q; rw [diagonal_mul, mul_diagonal]; exact h p q
  rcases g with _ | _ | _ | i
  · refine key (fromBlocks (fromBlocks 0 (-Complex.I • 1) (Complex.I • 1) 0) 0 0
      (sgn (-1) • fromBlocks 0 (-Complex.I • 1) (Complex.I • 1) 0))
      (fromBlocks 0 (-Complex.I • 1) (Complex.I • 1) 0) ?_
    rintro ((⟨a, p⟩ | ⟨a, p⟩) | (⟨a, p⟩ | ⟨a, p⟩)) ((⟨b, q⟩ | ⟨b, q⟩) | (⟨b, q⟩ | ⟨b, q⟩)) <;>
      simp [loopDoubleSign, locSumEquiv, one_apply] <;> (by_cases hab : a = b <;>
        by_cases hpq : p = q <;> simp [hab, hpq])
  · refine key (fromBlocks 0 1 1 0) (fromBlocks (fromBlocks 0 1 1 0 ⊗ₖ siteMat M (1 * 1)) 0 0
      (sgn ((-1) * (1 * 1)) • (fromBlocks 0 1 1 0 ⊗ₖ siteMat M (1 * 1)))) ?_
    rintro ((⟨a, p⟩ | ⟨a, p⟩) | (⟨a, p⟩ | ⟨a, p⟩)) ((⟨b, q⟩ | ⟨b, q⟩) | (⟨b, q⟩ | ⟨b, q⟩)) <;>
      simp [loopDoubleSign, locSumEquiv, siteMat_one, one_apply] <;> by_cases hab : a = b <;>
      by_cases hpq : p = q <;> simp [hab, hpq]
  · refine key (fromBlocks 0 (-(Complex.I • 1)) (Complex.I • 1) 0)
      (fromBlocks (fromBlocks 0 (-(Complex.I • 1)) (Complex.I • 1) 0 ⊗ₖ siteMat M (1 * 1)) 0 0
      (sgn ((-1) * (1 * 1)) •
        (fromBlocks 0 (-(Complex.I • 1)) (Complex.I • 1) 0 ⊗ₖ siteMat M (1 * 1)))) ?_
    rintro ((⟨a, p⟩ | ⟨a, p⟩) | (⟨a, p⟩ | ⟨a, p⟩)) ((⟨b, q⟩ | ⟨b, q⟩) | (⟨b, q⟩ | ⟨b, q⟩)) <;>
      simp [loopDoubleSign, locSumEquiv, siteMat_one, one_apply] <;> by_cases hab : a = b <;>
      by_cases hpq : p = q <;> simp [hab, hpq]
  · refine key
      (fromBlocks (fromBlocks (R.U i ⊗ₖ siteMat M (G.refl e i)) 0 0
          (sgn (G.c i * G.refl e i) • (R.U i ⊗ₖ siteMat M (G.refl e i)))) 0 0
        (sgn (G.c i * e i) • fromBlocks (R.U i ⊗ₖ siteMat M (G.refl e i)) 0 0
          (sgn (G.c i * G.refl e i) • (R.U i ⊗ₖ siteMat M (G.refl e i)))))
      (fromBlocks
        (fromBlocks (R.U i) 0 0 (sgn (G.c i * e i) • R.U i) ⊗ₖ siteMat M (G.refl e i)) 0 0
        (sgn (G.c i * G.refl e i) •
          (fromBlocks (R.U i) 0 0 (sgn (G.c i * e i) • R.U i) ⊗ₖ
            siteMat M (G.refl e i)))) ?_
    rintro ((⟨a, p⟩ | ⟨a, p⟩) | (⟨a, p⟩ | ⟨a, p⟩)) ((⟨b, q⟩ | ⟨b, q⟩) | (⟨b, q⟩ | ⟨b, q⟩)) <;>
      simp [loopDoubleSign, locSumEquiv] <;> ring

omit [TopologicalSpace X] in
/-- The signs intertwine the localizer of doubled coefficients and the doubled localizer. -/
lemma loopDoubleSign_ham {a : ℤ → X → Matrix n n ℂ} {b : ℤ → X → Matrix (n ⊕ n) (n ⊕ n) ℂ}
    (h : ∀ j x, b j x = fromBlocks (a j x) 0 0 (-a j x)) (w : X → Site M → Site M → ℝ)
    (δ : X → Site M → ℝ) (x : X) :
    diagonal (loopDoubleSign n M) *
        fromBlocks (localizer a w δ x) 0 0 (-localizer a w δ x) =
      (localizer b w δ x).submatrix (locSumEquiv n n M) (locSumEquiv n n M) *
        diagonal (loopDoubleSign n M) := by
  ext ((⟨a, p⟩ | ⟨a, p⟩) | (⟨a, p⟩ | ⟨a, p⟩)) ((⟨b, q⟩ | ⟨b, q⟩) | (⟨b, q⟩ | ⟨b, q⟩)) <;>
    rw [diagonal_mul, mul_diagonal] <;>
    simp [loopDoubleSign, localizer, locMat, posMat, locSumEquiv, h, diagonal_apply] <;>
    (split_ifs <;> simp)

/-- The localizers of a doubled pair of loops are the double of the localizers. -/
lemma cls_locPair_double (d : Data G (loopAct τ e) (Y ×ˢ Set.univ) n)
    (w : Data ((G.ext (G.refl e)).ext (extSign (G.refl e) e))
      (loopAct (extAct (extSign (G.refl e) e) (extAct (G.refl e) τ))
        (extSign (extSign (G.refl e) e) (extSign (G.refl e) e))) (Y ×ˢ Set.univ) (n ⊕ n))
    {N : ℕ} {μ : ℝ} {M : ℕ} (rd : Ready d N μ M) (rw' : Ready w N μ M)
    (hrep : w.rep = (dblExt G e).rep (Morita.dblRep (fun i => G.c i * e i) d.rep))
    (hH : ∀ q, w.H q = fromBlocks (d.H q) 0 0 (-d.H q))
    (hH₀ : ∀ q, w.H₀ q = fromBlocks (d.H₀ q) 0 0 (-d.H₀ q)) :
    Phases.cls (locPair w N μ M rw') =
      (loopExt G e).push (respects_loopExt τ e)
        (Morita.double _ (Phases.cls (locPair d N μ M rd))) := by
  rw [Morita.double_cls, Change.push_cls,
    ← Phases.cls_reindex (locPair w N μ M rw') (locSumEquiv n n M)]
  set σ := loopDoubleSign n M with hσdef
  have hσ : ∀ p, σ p * σ p = 1 ∧ (starRingEnd ℂ) (σ p) = σ p := by
    rintro (p | p | p) <;> simp [hσdef, loopDoubleSign]
  have hcj : ∀ b, cj b (diagonal σ) = diagonal σ := fun b => by
    cases b
    · rfl
    · ext p q
      by_cases h : p = q
      · subst h; simp [cj, (hσ p).2]
      · simp [cj, h]
  have hσσ : (diagonal σ)ᴴ = diagonal σ := by
    rw [diagonal_conjTranspose]; exact congrArg _ (funext fun p => (hσ p).2)
  have hcoef : ∀ {F : X × Circle → Matrix n n ℂ}
      {F' : X × Circle → Matrix (n ⊕ n) (n ⊕ n) ℂ},
      (∀ q, F' q = fromBlocks (F q) 0 0 (-F q)) → ∀ j x,
      coef N F' j x = fromBlocks (coef N F j x) 0 0 (-coef N F j x) := fun h j x => by
    ext (a | a) (b | b) <;> simp [coef, h, Matrix.sum_apply]
  refine Phases.cls_iso (W := diagonal σ) ⟨?_, ?_, fun g => ?_, fun x => ?_, fun x => ?_⟩
  · rw [hσσ, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext fun p => (hσ p).1)
  · rw [hσσ, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext fun p => (hσ p).1)
  · rw [hcj]
    simp only [Data.reindex_rep, Rep.reindex, locPair, localizerPair, hrep]
    exact loopDoubleSign_rep d.rep e g
  · simp only [Data.reindex_H, Change.data, Morita.dblData, locPair, localizerPair]
    exact loopDoubleSign_ham (hcoef hH) _ _ x
  · simp only [Data.reindex_H₀, Change.data, Morita.dblData, locPair, localizerPair]
    exact loopDoubleSign_ham (hcoef hH₀) _ _ x

/-- The loop of a doubled pair is the double of its loop. -/
lemma alpha_addTwo [CompactSpace X] (u : Phases G (suspAct τ e) (suspSet Y)) :
    alpha ((G.ext (G.refl e)).ext (extSign (G.refl e) e))
        (extAct (extSign (G.refl e) e) (extAct (G.refl e) τ))
        (extSign (extSign (G.refl e) e) (extSign (G.refl e) e)) Y
        (Phases.map (ContinuousMap.id _) (isMap_suspExtTwo τ e Y)
          (addTwo G (suspAct τ e) e (suspSet Y) u)) =
      (loopExt G e).push (respects_loopExt τ e) (Morita.double _ (alpha G τ e Y u)) := by
  suffices h : (alpha ((G.ext (G.refl e)).ext (extSign (G.refl e) e))
        (extAct (extSign (G.refl e) e) (extAct (G.refl e) τ))
        (extSign (extSign (G.refl e) e) (extSign (G.refl e) e)) Y).comp
      ((Phases.map (ContinuousMap.id _) (isMap_suspExtTwo τ e Y)).comp
        (addTwo G (suspAct τ e) e (suspSet Y)).toAddMonoidHom) =
      ((loopExt G e).push (respects_loopExt τ e)).comp
        ((Morita.double _).comp (alpha G τ e Y)) from DFunLike.congr_fun h u
  refine Phases.hom_ext fun {k} d => ?_
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, addTwo_cls, Phases.map_cls,
    alpha_cls]
  set w := foldData (((dblExt G e).data (respects_dblExt _ e)
    (Morita.dblData (fun i => G.c i * e i) d)).comap (ContinuousMap.id _)
      (isMap_suspExtTwo τ e Y)) with hw
  set d' := foldData d with hd'
  obtain ⟨N, hNw, hNd⟩ := ((locClass_spec w).and (locClass_spec d')).exists
  obtain ⟨μ, hμw, hμd⟩ := (hNw.and hNd).exists
  obtain ⟨M, hM⟩ : ∃ M : ℕ, μ + N ≤ M := exists_nat_ge _
  obtain ⟨rw', ew⟩ := hμw M hM
  obtain ⟨rd, ed⟩ := hμd M hM
  rw [← ew, ← ed, locVal_eq rw', locVal_eq rd]
  refine cls_locPair_double d' w rd rw' rfl (fun q => ?_) fun q => ?_ <;>
  · show foldHam _ _ q = fromBlocks (foldHam _ _ q) 0 0 (-foldHam _ _ q)
    simp only [foldHam]
    split_ifs <;> rfl

end FreeFermion
