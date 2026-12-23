/-
Composites of the maps of isotopies of the plane.
-/
import Canon.Lemmas.FloerLinks.FoamKom
import Canon.Lemmas.FloerLinks.TraceMatching.Ends
import Canon.Lemmas.FoamCategories.Lasagna.IdentityEvent
import Canon.Lemmas.FoamCategories.Lasagna.ProductFoam

/-!
# Composites of isotopy maps

The composite of the maps of two isotopies consists on every resolution of the trace of the
isotopy run through both, with the sign of the composite renumbering.  The order of two distant
points of one segment need not survive subdividing and joining segments again, so composites keep
only the carried crossings and plain segments and the traces.

* `FloerLinks.TraceMatching.IsTraceMap`: what composites of isotopy maps keep.
* `FloerLinks.TraceMatching.IsTraceMap.exists_comp`: composites.
* `FloerLinks.TraceMatching.exists_isTracingMap_id`: the identity.
-/

noncomputable section

open Set GlFoam FoamCat CategoryTheory

namespace FloerLinks.TraceMatching

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {A B C : DrawnDiagram}

/-- The map is made of the traces of an isotopy that carries the crossings and the plain segments
of the one diagram onto those of the other, with the sign of renumbering. -/
structure IsTraceMap (ω : PlaneIsotopy) (σ : Fin A.numCrossings ≃ Fin B.numCrossings)
    (f : GradedChainMap N A B 0) : Prop where
  uncoloured : A.IsUncoloured
  uncoloured' : B.IsUncoloured
  corner : ∀ c, ω.toFun 1 (A.tail (A.overEdge c)) = B.tail (B.overEdge (σ c)) ∧
    ω.toFun 1 (A.head (A.overEdge c)) = B.head (B.overEdge (σ c)) ∧
    ω.toFun 1 (A.tail (A.underEdge c)) = B.tail (B.underEdge (σ c)) ∧
    ω.toFun 1 (A.head (A.underEdge c)) = B.head (B.underEdge (σ c))
  positive : ∀ c, B.IsPositive (σ c) ↔ A.IsPositive c
  plain : ω.toFun 1 '' plainSupport A = plainSupport B
  component_eq_zero : ∀ (r : A.State) (r' : B.State),
    (∃ c, (r c : ℕ) ≠ r' (σ c)) → f.component r r' = 0
  component_eq : ∀ (r : A.State) (r' : B.State), (∀ c, (r c : ℕ) = r' (σ c)) →
    ∃ W : FoamBetween (A.resolution r) (B.resolution r'),
      IsTraceFoam ω W ∧ f.component r r' = renumberSign σ r • StateSpace.foamMap N ℤ W

/-- The map of an isotopy is made of its traces. -/
theorem isTraceMap_of_isTracingMap {ψ : PlaneIsotopy}
    {σ : Fin A.numCrossings ≃ Fin B.numCrossings} {f : GradedChainMap N A B 0}
    (h : IsTracingMap ψ σ f) : IsTraceMap ψ σ f :=
  ⟨h.1, h.2.1, h.2.2.1.1, h.2.2.1.2.1, h.2.2.1.2.2.1, fun r r' => (h.2.2.2 r r').1,
    fun r r' => (h.2.2.2 r r').2⟩

/-- **Identity.**  The constant isotopy has the identity as its map. -/
theorem exists_isTracingMap_id {D : DrawnDiagram} (hD : D.IsUncoloured) :
    ∃ F : GradedChainMap N D D 0, IsTracingMap PlaneIsotopy.refl (Equiv.refl _) F ∧
      FoamKom.homMk (X := (⟨D⟩ : FoamKom N)) (Y := ⟨D⟩) F = 𝟙 _ := by
  obtain ⟨F, hF, hid⟩ := exists_isotopyMap_refl (N := N) hD
  exact ⟨F, hF, (FoamKom.homMk_eq_iff.2 (FoamKom.isHomotopic_of_eq rfl hid)).trans
    (FoamKom.homMk_identity _)⟩

/-- An isotopy run through two, at double speed. -/
def concat (ψ χ : PlaneIsotopy) : PlaneIsotopy :=
  ⟨fun z => (ψ.toFun (min (2 * z) 1)).trans (χ.toFun (max (2 * z - 1) 0)), by
    refine ⟨?_, fun x => ?_⟩
    · exact χ.2.1.comp (f := fun p : ℝ × (ℝ × ℝ) =>
        (max (2 * p.1 - 1) 0, ψ.toFun (min (2 * p.1) 1) p.2)) (Continuous.prodMk (by fun_prop)
          (ψ.2.1.comp (f := fun p : ℝ × (ℝ × ℝ) => (min (2 * p.1) 1, p.2)) (by fun_prop)))
    · show χ.toFun (max (2 * 0 - 1) 0) (ψ.toFun (min (2 * 0) 1) x) = x
      norm_num
      rw [show ψ.toFun 0 x = x from ψ.2.2 x]
      exact χ.2.2 x⟩

theorem concat_of_le (ψ χ : PlaneIsotopy) {z : ℝ} (hz : z ≤ 1) (x : ℝ × ℝ) :
    (concat ψ χ).toFun (z / 2) x = ψ.toFun z x := by
  show χ.toFun (max (2 * (z / 2) - 1) 0) (ψ.toFun (min (2 * (z / 2)) 1) x) = _
  rw [show 2 * (z / 2) = z by ring, min_eq_left hz, max_eq_right (by linarith)]
  exact χ.2.2 _

theorem concat_of_ge (ψ χ : PlaneIsotopy) {z : ℝ} (hz : 0 ≤ z) (x : ℝ × ℝ) :
    (concat ψ χ).toFun ((z + 1) / 2) x = χ.toFun z (ψ.toFun 1 x) := by
  show χ.toFun (max (2 * ((z + 1) / 2) - 1) 0) (ψ.toFun (min (2 * ((z + 1) / 2)) 1) x) = _
  rw [show 2 * ((z + 1) / 2) = z + 1 by ring, min_eq_right (by linarith),
    show z + 1 - 1 = z by ring, max_eq_left hz]

theorem concat_one (ψ χ : PlaneIsotopy) (x : ℝ × ℝ) :
    (concat ψ χ).toFun 1 x = χ.toFun 1 (ψ.toFun 1 x) := by
  have := concat_of_ge ψ χ zero_le_one x
  rwa [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at this

/-- Stacked traces are the trace of the isotopy run through both. -/
theorem isTraceFoam_stack {Γ Γ' Γ'' : PlaneWeb} {ψ χ : PlaneIsotopy} {W : FoamBetween Γ Γ'}
    {W' : FoamBetween Γ' Γ''} (hW : IsTraceFoam ψ W) (hW' : IsTraceFoam χ W') :
    IsTraceFoam (concat ψ χ) (W.stack W') := by
  refine ⟨isUndecorated_stack hW.1 hW'.1, ?_⟩
  rw [foamSupport_stack, hW.2, hW'.2, ← image_webSupport hW]
  ext ⟨y, z⟩
  constructor
  · rintro (⟨⟨u, w⟩, ⟨hw, x, hx, hu⟩, e⟩ | ⟨⟨u, w⟩, ⟨hw, _, ⟨x, hx, rfl⟩, hu⟩, e⟩) <;>
      simp only [lowerHalf, upperHalf, Prod.mk.injEq] at e hu hw <;> subst hu <;>
      obtain ⟨rfl, rfl⟩ := e
    · exact ⟨⟨by linarith [hw.1], by linarith [hw.2]⟩, x, hx, concat_of_le ψ χ hw.2 x⟩
    · exact ⟨⟨by linarith [hw.1], by linarith [hw.2]⟩, x, hx, concat_of_ge ψ χ hw.1 x⟩
  · rintro ⟨hz, x, hx, hy⟩
    dsimp only at hz hy
    subst hy
    rcases le_total z (1 / 2) with h | h
    · refine .inl ⟨(ψ.toFun (2 * z) x, 2 * z),
        ⟨⟨by linarith [hz.1], by linarith⟩, x, hx, rfl⟩, ?_⟩
      have := concat_of_le ψ χ (z := 2 * z) (by linarith) x
      rw [show 2 * z / 2 = z by ring] at this
      exact Prod.ext this.symm (show 2 * z / 2 = z by ring)
    · refine .inr ⟨(χ.toFun (2 * z - 1) (ψ.toFun 1 x), 2 * z - 1),
        ⟨⟨by linarith, by linarith [hz.2]⟩, _, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      have := concat_of_ge ψ χ (z := 2 * z - 1) (by linarith) x
      rw [show (2 * z - 1 + 1) / 2 = z by ring] at this
      exact Prod.ext this.symm (show (2 * z - 1 + 1) / 2 = z by ring)

/-- Signs of renumberings multiply. -/
theorem renumberSign_trans (σ : Fin A.numCrossings ≃ Fin B.numCrossings)
    (τ : Fin B.numCrossings ≃ Fin C.numCrossings) {r : A.State} {s : B.State}
    (h : ∀ c, (r c : ℕ) = s (σ c)) :
    renumberSign (σ.trans τ) r = renumberSign σ r * renumberSign τ s := by
  classical
  simp only [renumberSign, ← Units.val_mul, ← Int.negOnePow_add, Finset.sum_filter]
  set f : Fin A.numCrossings × Fin A.numCrossings → ℤ :=
    fun x => (((r x.1 : ℕ) * (r x.2 : ℕ) : ℕ) : ℤ) with hf
  set g : Fin A.numCrossings × Fin A.numCrossings → ℤ :=
    fun x => if σ x.1 < σ x.2 ∧ τ (σ x.2) < τ (σ x.1) then f x else 0 with hg
  set k : Fin A.numCrossings × Fin A.numCrossings → ℤ :=
    fun x => if x.1 < x.2 ∧ σ x.2 < σ x.1 ∧ τ (σ x.1) < τ (σ x.2) then f x else 0 with hk
  have hτ : (∑ y : Fin B.numCrossings × Fin B.numCrossings,
      if y.1 < y.2 ∧ τ y.2 < τ y.1 then (((s y.1 : ℕ) * (s y.2 : ℕ) : ℕ) : ℤ) else 0) =
      ∑ x, if x.1 < x.2 then g x + g x.swap else 0 := by
    have hpull : (∑ y : Fin B.numCrossings × Fin B.numCrossings,
        if y.1 < y.2 ∧ τ y.2 < τ y.1 then (((s y.1 : ℕ) * (s y.2 : ℕ) : ℕ) : ℤ) else 0) =
        ∑ x, g x := by
      refine ((σ.prodCongr σ).sum_comp _).symm.trans (Finset.sum_congr rfl fun x _ => ?_)
      rcases x with ⟨a, b⟩
      simp [hg, hf, h]
      rfl
    rw [hpull]
    calc ∑ x, g x = ∑ x, ((if x.1 < x.2 then g x else 0) + if x.2 < x.1 then g x else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rcases lt_trichotomy x.1 x.2 with hx | hx | hx
          · simp [hx, hx.not_gt]
          · simp [hg, hx]
          · simp [hx, hx.not_gt]
      _ = _ := by
          rw [Finset.sum_add_distrib,
            ← (Equiv.prodComm (Fin A.numCrossings) (Fin A.numCrossings)).sum_comp
              fun x => if x.2 < x.1 then g x else 0, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x.1 < x.2 <;> simp [hx]
  rw [hτ]
  refine congrArg Units.val ?_
  refine (Int.negOnePow_eq_iff _ _).2 ⟨-∑ x, k x, ?_⟩
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [hg, hk, Equiv.trans_apply, Prod.fst_swap, Prod.snd_swap,
    show f x.swap = f x by simp [hf, mul_comm]]
  by_cases hx : x.1 < x.2
  · rcases lt_trichotomy (σ x.1) (σ x.2) with h₁ | h₁ | h₁
    · by_cases h₂ : τ (σ x.2) < τ (σ x.1) <;> simp [hx, h₁, h₁.not_gt, h₂, hf]
    · exact absurd (σ.injective h₁) hx.ne
    · rcases lt_trichotomy (τ (σ x.1)) (τ (σ x.2)) with h₂ | h₂ | h₂
      · simp [hx, h₁, h₁.not_gt, h₂, h₂.not_gt, hf]
      · exact absurd (σ.injective (τ.injective h₂)) hx.ne
      · simp [hx, h₁, h₁.not_gt, h₂, h₂.not_gt]
  · simp [hx]

/-- A value of a chain map on one summand is given by its components. -/
theorem toFun_single {d : ℤ} (f : GradedChainMap N A B d) {i : ℤ}
    [DecidableEq {r : A.State // A.stateDegree r = i}]
    (s : {r : A.State // A.stateDegree r = i}) (t : {r : B.State // B.stateDegree r = i})
    (x : StateSpace N ℤ (A.resolution s.1)) :
    f.toFun i (Pi.single s x) t = f.component s.1 t.1 x := by
  obtain ⟨r, rfl⟩ := s
  rw [GradedChainMap.component, dif_pos t.2]
  simp only [LinearMap.comp_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_single]
  congr!

/-- Multiples by integers of composed linear maps. -/
theorem zsmul_comp_zsmul {R M M' M'' : Type*} [Semiring R] [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup M''] [Module R M] [Module R M'] [Module R M''] (a b : ℤ) (f : M →ₗ[R] M')
    (g : M' →ₗ[R] M'') : (b • g).comp (a • f) = (a * b) • g.comp f :=
  LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_zsmul, smul_smul, mul_comm a]

/-- **Composites.**  The composite of two such maps is one, for the isotopy run through both. -/
theorem IsTraceMap.exists_comp {ψ χ : PlaneIsotopy} {σ : Fin A.numCrossings ≃ Fin B.numCrossings}
    {τ : Fin B.numCrossings ≃ Fin C.numCrossings} {F : GradedChainMap N A B 0}
    {G : GradedChainMap N B C 0} (hF : IsTraceMap ψ σ F) (hG : IsTraceMap χ τ G) :
    ∃ ω : PlaneIsotopy, (∀ x, ω.toFun 1 x = χ.toFun 1 (ψ.toFun 1 x)) ∧
      ∃ H : GradedChainMap N A C 0, IsTraceMap ω (σ.trans τ) H ∧
        ∀ i, H.toFun i = (G.toFun i).comp (F.toFun i) := by
  classical
  let H : GradedChainMap N A C 0 :=
    { toFun := (FoamKom.compose F G).toFun
      comm := (FoamKom.compose F G).comm
      shifts := fun i j x hx => by simpa using (FoamKom.compose F G).shifts i j x hx }
  refine ⟨concat ψ χ, concat_one ψ χ, H, ?_, fun _ => rfl⟩
  have hone : ∀ {D : DrawnDiagram}, D.IsUncoloured → ∀ c,
      min (D.leftColour c) (D.rightColour c) + 1 = 2 := fun hD c => by
    simp [DrawnDiagram.leftColour, DrawnDiagram.rightColour, show ∀ e, _ = 1 from hD]
  let next := fun r : A.State => (fun c' => ⟨r (σ.symm c'), by
    have := (r (σ.symm c')).2
    have := hone hF.uncoloured (σ.symm c')
    have := hone hF.uncoloured' c'
    omega⟩ : B.State)
  have hnext : ∀ r c, (r c : ℕ) = next r (σ c) := fun r c =>
    congrArg (fun d => (r d : ℕ)) (σ.symm_apply_apply c).symm
  have hdeg : ∀ r, B.stateDegree (next r) = A.stateDegree r := fun r => by
    unfold DrawnDiagram.stateDegree
    rw [← σ.sum_comp]
    refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
    rw [← hnext]
    simp only [DrawnDiagram.crossingSign, hF.positive]
  have hcomp : ∀ (r : A.State) (r'' : C.State),
      H.component r r'' = (G.component (next r) r'').comp (F.component r (next r)) := by
    intro r r''
    by_cases hd : C.stateDegree r'' = A.stateDegree r
    · refine LinearMap.ext fun x => ?_
      rw [GradedChainMap.component, dif_pos hd]
      show G.toFun _ (F.toFun _ (Pi.single ⟨r, rfl⟩ x)) ⟨r'', hd⟩ = _
      have hval : F.toFun _ (Pi.single ⟨r, rfl⟩ x) =
          Pi.single ⟨next r, hdeg r⟩ (F.component r (next r) x) := funext fun s => by
        rcases eq_or_ne s ⟨next r, hdeg r⟩ with rfl | hne
        · rw [Pi.single_eq_same, toFun_single]
        · rw [Pi.single_eq_of_ne hne, toFun_single, hF.component_eq_zero]
          · rfl
          by_contra! hc
          refine hne (Subtype.ext (funext fun c' => Fin.ext ?_))
          obtain ⟨c, rfl⟩ := σ.surjective c'
          exact (hc c).symm.trans (hnext r c)
      rw [hval, toFun_single]
      rfl
    · rw [GradedChainMap.component, dif_neg hd]
      symm
      rw [GradedChainMap.component, dif_neg (fun h => hd (h.trans (hdeg r))), LinearMap.zero_comp]
  refine ⟨hF.uncoloured, hG.uncoloured', fun c => ?_,
    fun c => (hG.positive (σ c)).trans (hF.positive c), ?_, fun r r'' ⟨c, hc⟩ => ?_,
    fun r r'' h => ?_⟩
  · obtain ⟨a, b, a', b'⟩ := hF.corner c
    simp only [concat_one, a, b, a', b', Equiv.trans_apply]
    exact hG.corner (σ c)
  · rw [← hG.plain, ← hF.plain, image_image]
    exact image_congr fun x _ => concat_one ψ χ x
  · rw [hcomp, hG.component_eq_zero (next r) r'' ⟨σ c, (hnext r c) ▸ hc⟩, LinearMap.zero_comp]
  · obtain ⟨W, hW, hFW⟩ := hF.component_eq r (next r) (hnext r)
    obtain ⟨W', hW', hGW⟩ := hG.component_eq (next r) r'' fun c' => by
      obtain ⟨c, rfl⟩ := σ.surjective c'
      exact (hnext r c).symm.trans (h c)
    refine ⟨W.stack W', isTraceFoam_stack hW hW', ?_⟩
    rw [hcomp, hFW, hGW, renumberSign_trans σ τ (hnext r), foamMap_stack]
    exact zsmul_comp_zsmul _ _ _ _

/-- Composites up to homotopy. -/
theorem IsTraceMap.trans {ψ χ : PlaneIsotopy} {σ : Fin A.numCrossings ≃ Fin B.numCrossings}
    {τ : Fin B.numCrossings ≃ Fin C.numCrossings} {F : GradedChainMap N A B 0}
    {G : GradedChainMap N B C 0} (hF : IsTraceMap ψ σ F) (hG : IsTraceMap χ τ G) :
    ∃ ω : PlaneIsotopy, (∀ x, ω.toFun 1 x = χ.toFun 1 (ψ.toFun 1 x)) ∧
      ∃ H : GradedChainMap N A C 0, IsTraceMap ω (σ.trans τ) H ∧
        FoamKom.homMk (X := (⟨A⟩ : FoamKom N)) (Y := ⟨C⟩) H =
          FoamKom.homMk (X := (⟨A⟩ : FoamKom N)) (Y := ⟨B⟩) F ≫
            FoamKom.homMk (X := (⟨B⟩ : FoamKom N)) (Y := ⟨C⟩) G := by
  obtain ⟨ω, hω, H, hH, h⟩ := hF.exists_comp hG
  exact ⟨ω, hω, H, hH, FoamKom.homMk_eq_iff.2 (FoamKom.isHomotopic_of_eq (add_zero 0).symm h)⟩

end FloerLinks.TraceMatching
