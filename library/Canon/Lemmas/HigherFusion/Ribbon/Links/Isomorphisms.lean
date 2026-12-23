import Canon.Lemmas.HigherFusion.Ribbon.Cells.Basic
import Canon.Lemmas.HigherFusion.Ribbon.Links.Families
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Conjugate

/-!
# Isomorphisms keep fibre bundles over the walls

Framed isomorphisms of the stratified spaces of cells are fibre bundles over the walls.  So bundles
over the simplex that are isomorphic to constructible ones are constructible.

## Main results

* `HigherFusion.Region.isCleanOver_of_det_ne_zero`: the condition for isomorphisms.
* `HigherFusion.Region.SimplexBundle.Conjugation.isConstructible`: conjugate bundles.
-/

open Filter Set Topology

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube simplex)

/-- Points near `x` can be moved vertically to the height of `x` in a neighbourhood of `x`. -/
theorem eventually_update_mem {T : Type*} [TopologicalSpace T] {x : (Fin 3 → ℝ) × T}
    {O : Set ((Fin 3 → ℝ) × T)} (hO : O ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ uIcc (x.1 2) (y.1 2), (Function.update y.1 2 t, y.2) ∈ O := by
  have h : ∀ᶠ y in 𝓝 x, ∀ c ∈ Icc (0 : ℝ) 1,
      (Function.update y.1 2 (x.1 2 + c * (y.1 2 - x.1 2)), y.2) ∈ O := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun c _ => ?_
    have hc : Continuous fun z : ((Fin 3 → ℝ) × T) × ℝ =>
        (Function.update z.1.1 2 (x.1 2 + z.2 * (z.1.1 2 - x.1 2)), z.1.2) := by fun_prop
    refine hc.continuousAt.eventually_mem ?_
    simpa using hO
  filter_upwards [h] with y hy t ht
  rw [← segment_eq_uIcc, segment_eq_image'] at ht
  obtain ⟨c, hc, rfl⟩ := ht
  exact hy c hc

variable {p j : ℕ} {D E : Region (simplex p)} {U U' : Set ((simplex p).prod (cube j)).Space}
  {ψ : ((simplex p).prod (cube j)).Space → Fin 3 → ℝ}
  {A : ((simplex p).prod (cube j)).Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}

/-- **Framed isomorphisms of the stratified spaces of cells are fibre bundles over the walls.** -/
theorem isCleanOver_of_det_ne_zero (hD : ∃ J : SimplexCell p, D = J.cell.region)
    (hE : ∃ J : SimplexCell p, E = J.cell.region)
    (hU : ∃ O, IsOpen O ∧ U = O ∩ (resolved D {x | ∀ k, x.2.2 k ∈ Icc 0 1}).space)
    (hf : IsFramedMap (resolved D U) (resolved E U') U ψ A) (hd : ∀ x ∈ U, (A x 0).det ≠ 0) :
    IsCleanOver SameFace (D.pull Prod.fst).wall U ψ A := by
  obtain ⟨J, rfl⟩ := hD
  obtain ⟨K, rfl⟩ := hE
  intro x hx
  by_cases hw : x ∈ (J.cell.region.pull Prod.fst).wall
  swap
  · exact hf.isClean_of_det_ne_zero {s | SameFace s x.2} hx hw (hd x hx)
  obtain ⟨O, hO, rfl⟩ := hU
  refine hf.isClean_of_mem_wall {s | SameFace s x.2} hx hw (hd x hx) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_update_mem (hO.mem_nhds hx.1))] with y hy hyO
    have hs : y.2.1 = x.2.1 := hy.2.1
    refine ⟨fun t ht => ⟨hyO t ht, ?_, hy.1.2.2⟩, ?_⟩
    · have h₁ := hx.2.1.2
      have h₂ := hy.1.2.1.2
      have ht' : t ∈ Icc (J.cell.middle 0 y.2.1) (J.cell.middle (Fin.last _) y.2.1) :=
        (convex_Icc _ _).ordConnected.uIcc_subset (hs ▸ h₁) h₂ ht
      exact ⟨J.cell.mem_tubeSpace_of_eq (x := y.1) hy.1.2.1.1 (by simp) (by simp)
        (by simpa using ⟨(J.cell.middle_mem 0 _).1.trans_le ht'.1,
          ht'.2.trans_lt (J.cell.middle_mem _ _).2⟩), by simpa using ht'⟩
    · obtain ⟨i, hi⟩ := hw
      exact ⟨i, by simpa [hs] using hi⟩
  · have hF : ((range fun i => K.cell.middle i x.2.1) \ {ψ x 2}).Finite := (finite_range _).sdiff
    have hc : Tendsto (fun z : ((simplex p).prod (cube j)).Space => z.1 2) (𝓝 (ψ x, x.2))
      (𝓝 (ψ x 2)) := (by fun_prop : Continuous _).tendsto' _ _ rfl
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hc.eventually
      (hF.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))] with z hz hzF
    rintro ⟨i, hi⟩
    by_contra h
    exact hzF ⟨⟨i, by simpa [← hz.1] using hi.symm⟩, h⟩

section

variable {P : ParameterSpace} {R K N : Region P} {U V : Set P.Space} {ψ φ : P.Space → Fin 3 → ℝ}
  {A B : P.Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ} {r : P.Point → P.Point → Prop}

/-- The condition on parts of a family. -/
theorem IsCleanOver.mono {ψ' : P.Space → Fin 3 → ℝ}
    {A' : P.Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ} (h : IsCleanOver r R.wall U ψ A)
    (hr : ∀ s, r s s) (hVU : V ⊆ U) (hψ : ∀ x ∈ V, ψ' x = ψ x) (hA : ∀ x ∈ V, A' x 0 = A x 0) :
    IsCleanOver r R.wall V ψ' A' :=
  h.pull (θ := id) P.contDiff_vec_retract (fun _ hx => hVU hx) (fun _ _ _ _ h => h)
    (fun _ _ => Iff.rfl) hψ hA hr

/-- The condition on the composite of two framed maps, if the first one takes its open part to that
of the second. -/
theorem IsCleanOver.comp_of_mapsTo (hr : ∀ s, r s s) (hf : IsFramedMap R K U ψ A)
    (hg : IsFramedMap K N V φ B) (h : ∀ x ∈ U, (ψ x, x.2) ∈ V) (cf : IsCleanOver r R.wall U ψ A)
    (cg : IsCleanOver r K.wall V φ B) :
    IsCleanOver r R.wall U (U.indicator fun x => φ (ψ x, x.2))
      (U.indicator fun x t => B (ψ x, x.2) t * A x t) :=
  (cf.comp hf hg cg).mono hr (fun x hx => ⟨hx, h x hx⟩) (fun _ hx => indicator_of_mem hx _)
    fun _ hx => congrFun (indicator_of_mem hx _) 0

end

variable {n : ℕ} {b : SimplexBundle (simplex p) n}

/-- **Bundles that are isomorphic to constructible ones are constructible**, if their fibres are
stratified spaces of cells. -/
theorem SimplexBundle.Conjugation.isConstructible (κ : b.Conjugation) (hb : b.IsConstructible)
    (hJ : ∀ j, ∃ J : SimplexCell p, b.fibre j = J.cell.region)
    (hK : ∀ j, ∃ J : SimplexCell p, κ.fibre j = J.cell.region) : κ.bundle.IsConstructible := by
  intro i j h
  have hr (s : ((simplex p).prod (cube j)).Point) : SameFace s s := ⟨rfl, fun _ => Iff.rfl⟩
  have c₁ := isCleanOver_of_det_ne_zero (hK j) (hJ j) (κ.exists_isOpen j) (κ.isFramedMap_inv j)
    fun x hx => Matrix.det_ne_zero_of_left_inverse ((κ.map_inv j x hx).2 0)
  have c₂ := isCleanOver_of_det_ne_zero (hJ i) (hK i) (b.exists_isOpen i) (κ.isFramedMap_map i)
    fun x hx => Matrix.det_ne_zero_of_left_inverse ((κ.inv_map i x hx).2 0)
  have h₁ := κ.isFramedMap_inv_face i j
  have h₂ := b.isFramedMap_face h
  have h₃ := Map.isFramedMap_pull (P := (simplex p).prod (cube j)) (Q := (simplex p).prod (cube i))
    ⟨_, _, _, κ.isFramedMap_map i⟩ (isSmooth_lower h)
  have e₁ {x} (hx : x ∈ κ.U j ∩ {x | x.2.2 ∈ face i j}) := indicator_of_mem hx (κ.inv j)
  have e₂ {x} (hx : x ∈ κ.U j ∩ {x | x.2.2 ∈ face i j}) := indicator_of_mem hx (κ.invFrame j)
  have m₁ : ∀ x ∈ κ.U j ∩ {x | x.2.2 ∈ face i j}, ((κ.U j ∩ {x | x.2.2 ∈ face i j}).indicator
      (κ.inv j) x, x.2) ∈ b.U j ∩ {x | x.2.2 ∈ face i j} := fun x hx =>
    ⟨(e₁ hx).symm ▸ κ.inv_mem hx.1, hx.2⟩
  have h₄ := h₁.comp h₂ m₁
  have c₄ := IsCleanOver.comp_of_mapsTo hr h₁ h₂ m₁ (c₁.mono hr inter_subset_left (fun _ => e₁)
    fun _ hx => congrFun (e₂ hx) 0) (hb i j h)
  have c₅ := IsCleanOver.comp_of_mapsTo hr h₄ h₃ (fun x hx => (h₄.mapsTo x hx).2) c₄
    (c₂.pull (θ := Prod.map id (lower h)) (isSmooth_lower h) (fun _ hx => hx)
      (fun _ _ _ _ h => ⟨h.1, fun _ => h.2 _⟩) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) hr)
  have e₃ {x} (hx : x ∈ κ.U j ∩ {x | x.2.2 ∈ face i j}) : (κ.U j ∩ {x | x.2.2 ∈ face i j}).indicator
      (fun x => b.link i j h ((κ.U j ∩ {x | x.2.2 ∈ face i j}).indicator (κ.inv j) x, x.2)) x =
        b.link i j h (κ.inv j x, x.2) := (indicator_of_mem hx _).trans (by rw [e₁ hx])
  refine (congrArg₂ (IsCleanOver SameFace _ _) (indicator_congr fun x hx => ?_)
    (indicator_congr fun x hx => funext fun t => ?_)).mp c₅
  · rw [e₃ hx]
    rfl
  · rw [e₃ hx]
    refine congrArg (_ * ·) ((congrFun (indicator_of_mem hx _) t).trans ?_)
    rw [e₁ hx, e₂ hx]

end HigherFusion.Region

end
