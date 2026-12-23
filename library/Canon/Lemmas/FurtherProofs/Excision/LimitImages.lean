/-
The linearised operator of a cobordism has one extension by continuity.
-/
import Canon.Lemmas.FurtherProofs.Excision.CobordismOperator
import Canon.Lemmas.FurtherProofs.Excision.ExistsEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.FieldOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Official.LateModel

/-!
# The extension of the linearised operator of a cobordism

The linearised operator of a cobordism is given by a formula on smooth 1-forms and is extended by
continuity to the Sobolev spaces.  The images of the smooth 1-forms that tend to an element of these
spaces have one limit, also with a perturbation on the ends.  So the operator never takes the value
that is set for forms without such a limit.

## Main result

* `FarTopology.Excision.CobordismData.isLimitImage_iff_eq_linearised`: the value of the operator is
  the only limit of images.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision

section Extension

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄} {P : BifoldBundle A}
  {D : FrameOneForm A → FrameZeroForm A × FrameTwoForm A} {u : FrameOneForm A}

/-- Subsequences have the same limit. -/
theorem TendsToC1.comp {φ : ℕ → FrameOneForm A} (h : TendsToC1 φ u) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) : TendsToC1 (φ ∘ k) u := fun i C hC hc =>
  ⟨fun s hs => hk.eventually ((h i C hC hc).1 s hs),
    fun s hs => hk.eventually ((h i C hC hc).2 s hs)⟩

/-- If sequences of smooth 1-forms with one limit have images whose difference tends to zero, then
the images have one limit. -/
theorem existsUnique_isLimitImage_of_tendsto_sub (hu : IsC1 P u)
    (hD : ∀ φ ψ : ℕ → FrameOneForm A, (∀ n, P.IsOneForm (φ n)) → (∀ n, P.IsOneForm (ψ n)) →
      TendsToC1 φ u → TendsToC1 ψ u → ∀ i z,
        Tendsto (fun n => valueAt (D (φ n)) i z - valueAt (D (ψ n)) i z) atTop (𝓝 0)) :
    ∃! v, IsLimitImage P D u v := by
  obtain ⟨φ, hφ, h⟩ := hu
  have h1 (i : A.Index) (z : Coord 4) :
      ∃ v, Tendsto (fun n => valueAt (D (φ n)) i z) atTop (𝓝 v) := by
    refine cauchySeq_tendsto_of_complete (cauchySeq_iff_tendsto_dist_atTop_0.2
      (tendsto_of_seq_tendsto fun k hk => ?_))
    rw [← prod_atTop_atTop_eq] at hk
    have h2 := tendsto_fst.comp hk
    have h3 := tendsto_snd.comp hk
    have h4 := (hD _ _ (fun n => hφ (k n).1) (fun n => hφ (k n).2) (h.comp h2) (h.comp h3) i z).norm
    simp only [norm_zero, ← dist_eq_norm] at h4
    exact h4
  choose v hv using h1
  refine ⟨(fun i z => (v i z).1, fun i z => (v i z).2), ⟨φ, hφ, h, hv⟩, fun w ⟨ψ, hψ, hψu, hw⟩ =>
    ext_valueAt fun i z => ?_⟩
  have h2 := (hv i z).add (hD ψ φ hψ hφ hψu h i z)
  simp only [add_sub_cancel, add_zero] at h2
  exact tendsto_nhds_unique (hw i z) h2

/-- If the images have one limit, it is the value of the extension. -/
theorem isLimitImage_iff_eq_extendForms (h : ∃! v, IsLimitImage P D u v)
    {v : FrameZeroForm A × FrameTwoForm A} : IsLimitImage P D u v ↔ v = extendForms P D u := by
  obtain ⟨w, hw, hu⟩ := h
  rw [extendForms_eq hw hu]
  exact ⟨hu v, fun h => h ▸ hw⟩

end Extension

namespace CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} [Nonempty X.Y] [Nonempty X'.Y]
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ w₄}

attribute [local instance] borel

local instance (X : TwistedLink) : BorelSpace X.Y := ⟨rfl⟩

/-- **The equation of a cobordism** is that of a perturbation over an orbifold whose ends begin with
the terms on the ends of the cobordism and whose connection has the given limits. -/
theorem exists_isTermOf_isBetween (hc : Supplements.IsBetween E.leftEnd E.rightEnd α β c)
    [MeasurableSpace W] [BorelSpace W] [LindelofSpace W] :
    ∃ (S : ∀ e, SliceTerm (E.slices α β e).quaternions) (δ : ℝ) (_ : δ = 1)
      (m : (E.bifoldEnds hc.1 hc.2).Model E.isOriented E.isConvex S δ) (Q : Perturbation m.bundle),
      (∀ e, (E.slices α β e).IsTermOf (S e) (E.endGradient α β e)) ∧
        m.IsTermOf Q.toFun (E.endTerm α β) ∧ Supplements.IsBetween E.leftEnd E.rightEnd α β
          (c.withForm ⟨m.form, m.isConnection⟩) := by
  obtain ⟨S, hS⟩ := E.exists_sliceTerms α β
  obtain ⟨m⟩ := BifoldEnds.nonempty_model (ho := E.isOriented) (hA := E.isConvex) (S := S)
    (D := E.bifoldEnds hc.1 hc.2) c.isConnection (one_half_pos (α := ℝ))
  obtain ⟨Q, hQ⟩ := exists_isTermOf (m := m) (by norm_num) (by norm_num) (fun e => (hS e).1)
    fun e => (hS e).2.1
  have hm (e : Fin 1 ⊕ Fin 1) : E.endForm α β α.form β.form e = (E.slices α β e).form :=
    Sum.rec (fun _ => rfl) (fun _ => rfl) e
  refine ⟨S, _, add_halves 1, m.late one_half_pos.le, Q, fun e => (hS e).1, hQ.late one_half_pos.le
    fun _ _ ht B => E.endTerm_eq_zero (ht.trans_eq (congrArg (1 + ·) (add_halves 1))) B,
      (E.isAsymptotic_withForm_iff hc.1 hc.2 ⟨m.form, m.isConnection⟩ ⟨α.form, α.isConnection⟩
        ⟨β.form, β.isConnection⟩).2 ((BifoldEnds.Model.tendsTo_iff (B₁ := m.form) (r' := 1 / 2)
          (fun e t ht => (hm e).symm ▸ m.isConstantAfter e t ht) (by norm_num)).2 fun e => ?_)⟩
  refine ⟨1, one_pos, fun i C _ _ k => ⟨0, fun t _ x _ => ?_⟩⟩
  have h0 : iteratedFDeriv ℝ k (fun _ : ℝ × Coord 3 => (0 : End3)) (t, x) = 0 :=
    congrFun iteratedFDeriv_fun_zero (t, x)
  simp only [sub_self, zero_mul, norm_le_zero_iff]
  exact ⟨h0, fun _ => h0⟩

/-- **The linearised operator of a cobordism is extended by continuity**: at every 1-form in the
weighted Sobolev space its value is the only limit of the images of smooth 1-forms that tend to this
form with their first derivatives. -/
theorem isLimitImage_iff_eq_linearised {ε : ℝ} {u : FrameOneForm E.atlas}
    (hu : u ∈ E.variations c ε) {v : FrameZeroForm E.atlas × FrameTwoForm E.atlas} :
    IsLimitImage c.bundle (linearised.operator E.metric c.form (E.perturb α β c)) u v ↔
      v = E.linearised α β c u := by
  refine isLimitImage_iff_eq_extendForms (existsUnique_isLimitImage_of_tendsto_sub
    (isC1_of_mem_weightedForms hu) fun φ ψ hφ hψ h h' i z => ?_)
  by_cases hb : Supplements.IsBetween E.leftEnd E.rightEnd α β c
  · have := (E.bifoldEnds hb.1 hb.2).sigmaCompactSpace
    borelize W
    obtain ⟨S, δ, hδ, m, Q, -, hQ, -⟩ := exists_isTermOf_isBetween hb
    exact tendsto_operator_sub hδ hQ c.isConnection hφ hψ h h' i z
  · have h0 : E.perturb α β c = fun _ => 0 := funext fun B => if_neg hb
    have h1 := (tendsto_operator (g := E.metric) hφ h c.form i z).sub
      (tendsto_operator (g := E.metric) hψ h' c.form i z)
    rwa [sub_self, ← h0] at h1

end CobordismData

end FarTopology.Excision
