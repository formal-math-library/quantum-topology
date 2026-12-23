import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Vectors
import Canon.Lemmas.Manifold.BoxFamily

/-!
# Bundles of manifolds with walls over a stratum are products

## Main definitions

* `HigherFusion.FramedFamily.IsProduct`: the product structures over a stratum.

## Main results

* `HigherFusion.FramedFamily.IsFibreBundle.exists_isProduct`: a fibre bundle over a stratum is the
  product with the fibre over the vertex.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)

namespace FramedFamily

variable {Q : ParameterSpace} {W : FramedFamily Q} {b b' b'' : Q.Point}

variable (W) in
/-- The isomorphisms of the fibres over two parameters, as manifolds with walls. -/
def FibreIso (b b' : Q.Point) : Prop :=
  ∃ α β : (Fin W.dim → ℝ) → Fin W.dim → ℝ,
    ExtendsSmoothlyOn α {y | (y, b) ∈ W.space} ∧ ExtendsSmoothlyOn β {y | (y, b') ∈ W.space} ∧
      (∀ y, (y, b) ∈ W.space → (α y, b') ∈ W.space ∧ β (α y) = y ∧
        ((α y, b') ∈ W.wall ↔ (y, b) ∈ W.wall)) ∧
          ∀ y, (y, b') ∈ W.space → (β y, b) ∈ W.space ∧ α (β y) = y

/-- Isomorphisms have inverses. -/
theorem FibreIso.symm (h : W.FibreIso b b') : W.FibreIso b' b := by
  obtain ⟨α, β, hα, hβ, h1, h2⟩ := h
  refine ⟨β, α, hβ, hα, fun y hy => ⟨(h2 y hy).1, (h2 y hy).2, ?_⟩, fun y hy =>
    ⟨(h1 y hy).1, (h1 y hy).2.1⟩⟩
  rw [← (h1 _ (h2 y hy).1).2.2, (h2 y hy).2]

/-- Isomorphisms compose. -/
theorem FibreIso.trans (h : W.FibreIso b b') (h' : W.FibreIso b' b'') : W.FibreIso b b'' := by
  obtain ⟨α, β, hα, hβ, h1, h2⟩ := h
  obtain ⟨α', β', hα', hβ', h1', h2'⟩ := h'
  refine ⟨fun y => α' (α y), fun y => β (β' y), hα'.comp hα fun y hy => (h1 y hy).1,
    hβ.comp hβ' fun y hy => (h2' y hy).1, fun y hy => ?_, fun y hy => ?_⟩
  · have h3 := h1 y hy
    have h4 := h1' _ h3.1
    exact ⟨h4.1, (congrArg β h4.2.1).trans h3.2.1, h4.2.2.trans h3.2.2⟩
  · have h3 := h2' y hy
    have h4 := h2 _ h3.1
    exact ⟨h4.1, (congrArg α' h4.2).trans h3.2⟩

/-- A smooth function on the points with parameters is smooth in the point alone. -/
theorem extendsSmoothlyOn_of_isSmoothOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Q.Points W.dim → F} {S : Set (Q.Points W.dim)} (hf : Q.IsSmoothOn f S) (b : Q.Point) :
    ExtendsSmoothlyOn (fun y => f (y, b)) {y | (y, b) ∈ S} := by
  refine ((ParameterSpace.isSmoothOn_iff.1 hf).comp (f := fun y : Fin W.dim → ℝ => (y, Q.vec b))
    (.of_contDiff (contDiff_id.prodMk contDiff_const) _) fun y hy => ?_).congr fun y _ => ?_
  · exact (congrArg (· ∈ S) (Q.ofVec_toVec (y, b))).mpr hy
  · exact (congrArg f (Q.ofVec_toVec (y, b))).symm

/-- The fibres of a fibre bundle over a connected set are isomorphic. -/
theorem IsFibreBundle.fibreIso {B : Set Q.Point} (h : W.IsFibreBundle B) (hB : IsPreconnected B)
    (hb : b ∈ B) (hb' : b' ∈ B) : W.FibreIso b b' := by
  refine hB.induction₂ W.FibreIso (fun b hb => ?_) (fun _ _ _ _ _ _ h h' => h.trans h')
    (fun _ _ _ _ h => h.symm) hb hb'
  obtain ⟨O, hO, τ, σ, hτ, hσ, h1, h2⟩ := h b hb
  filter_upwards [mem_nhdsWithin_of_mem_nhds hO, self_mem_nhdsWithin] with b' hb' hb''
  refine FibreIso.symm ⟨fun y => τ (y, b'), fun y => σ (y, b'), ?_, ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · exact (extendsSmoothlyOn_of_isSmoothOn hτ b').mono fun y hy => ⟨hy, hb', hb''⟩
  · exact (extendsSmoothlyOn_of_isSmoothOn hσ b').mono fun y hy => ⟨hy, hb', hb''⟩
  · exact h1 (y, b') hy ⟨hb', hb''⟩
  · exact h2 (y, b') hy ⟨hb', hb''⟩

variable {P : ParameterSpace} {j : ℕ} {W : FramedFamily (P.prod (cube j))}

/-- The stratum is connected. -/
theorem isPreconnected_overStratum (P : ParameterSpace) (j : ℕ) :
    IsPreconnected (overStratum P j) := by
  have hc : Convex ℝ {v : P.Vec × (Fin j → ℝ) | ∀ k, v.2 k ∈ Ioc (0 : ℝ) 1} := by
    have : {v : P.Vec × (Fin j → ℝ) | ∀ k, v.2 k ∈ Ioc (0 : ℝ) 1} =
        univ ×ˢ (univ.pi fun _ => Ioc (0 : ℝ) 1) := by
      ext v
      simp only [mem_ofPred_eq, mem_prod, mem_univ, true_and, mem_univ_pi]
    rw [this]
    exact convex_univ.prod (convex_pi fun _ _ => convex_Ioc _ _)
  have e : overStratum P j = (P.prod (cube j)).retract ''
      {v : P.Vec × (Fin j → ℝ) | ∀ k, v.2 k ∈ Ioc (0 : ℝ) 1} := by
    refine Set.ext fun b => ⟨fun hb => ⟨_, hb, (P.prod (cube j)).retract_vec b⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩
    exact hv
  exact e ▸ hc.isPreconnected.image _ (P.prod (cube j)).continuous_retract.continuousOn

/-- The product structure of a family over the stratum: `τ` leads to the fibre over the vertex,
where all coordinates are one, and `σ` back. -/
structure IsProduct (W : FramedFamily (P.prod (cube j)))
    (τ σ : (P.prod (cube j)).Points W.dim → Fin W.dim → ℝ) : Prop where
  smooth_fst : (P.prod (cube j)).IsSmoothOn τ {w ∈ W.space | w.2 ∈ overStratum P j}
  smooth_snd : (P.prod (cube j)).IsSmoothOn σ
    {w | (w.1, w.2.1, 1) ∈ W.space ∧ w.2 ∈ overStratum P j}
  fst : ∀ w ∈ W.space, w.2 ∈ overStratum P j → (τ w, w.2.1, 1) ∈ W.space ∧ σ (τ w, w.2) = w.1 ∧
    ((τ w, w.2.1, 1) ∈ W.wall ↔ w ∈ W.wall)
  snd : ∀ w : (P.prod (cube j)).Points W.dim, (w.1, w.2.1, 1) ∈ W.space → w.2 ∈ overStratum P j →
    (σ w, w.2) ∈ W.space ∧ τ (σ w, w.2) = w.1
  one : ∀ w ∈ W.space, w.2.2 = 1 → τ w = w.1

/-- **A fibre bundle over the stratum is the product with the fibre over the vertex.** -/
theorem IsFibreBundle.exists_isProduct [FiniteDimensional ℝ P.Vec]
    (h : W.IsFibreBundle (overStratum P j)) : ∃ τ σ, W.IsProduct τ σ := by
  let Q := P.prod (cube j)
  -- coordinates of the base
  let e := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := P.Vec)
    (F := Fin (Module.finrank ℝ P.Vec) → ℝ) (by simp)
  let ι := Fin (Module.finrank ℝ P.Vec) ⊕ Fin j
  let c : (ι → ℝ) → Q.Vec := fun x => (e.symm fun k => x (.inl k), fun k => x (.inr k))
  let c' : Q.Vec → ι → ℝ := fun v => Sum.elim (e v.1) v.2
  have hc : ContDiff ℝ ∞ c := (e.symm.contDiff.comp (contDiff_pi.2 fun k =>
    contDiff_apply ℝ ℝ _)).prodMk (contDiff_pi.2 fun k => contDiff_apply ℝ ℝ _)
  have hc' : ContDiff ℝ ∞ c' := contDiff_pi.2 fun k => by
    rcases k with k | k
    · exact (contDiff_apply ℝ ℝ k).comp (e.contDiff.comp contDiff_fst)
    · exact (contDiff_apply ℝ ℝ k).comp contDiff_snd
  have hcc' : ∀ v, c (c' v) = v := fun v => Prod.ext (e.symm_apply_apply v.1) rfl
  let r : (ι → ℝ) → Q.Point := fun x => Q.retract (c x)
  have hr : Continuous r := Q.continuous_retract.comp hc.continuous
  let I : ι → Set ℝ := Sum.elim (fun _ => univ) fun _ => Ioc 0 1
  have hI : ∀ i, (I i).OrdConnected := by
    rintro (k | k)
    exacts [ordConnected_univ, ordConnected_Ioc]
  have hE : ∀ i, ∃ l u V r, BoxBundle.IsExhaustion (I i) l u V r := by
    rintro (k | k)
    exacts [BoxBundle.exists_isExhaustion_univ, BoxBundle.exists_isExhaustion_Ioc]
  have hrB : ∀ x, x ∈ univ.pi I ↔ r x ∈ overStratum P j := fun x =>
    ⟨fun hx k => hx (.inr k) trivial, fun hx => by
      rintro (k | k) -
      exacts [trivial, hx k]⟩
  -- the model
  let b₀ : Q.Point := (P.retract 0, 1)
  have hb₀ : b₀ ∈ overStratum P j := fun k => ⟨one_pos, le_rfl⟩
  have hof : ∀ y x, Q.ofVec (N := W.dim) (y, c x) = (y, r x) := fun _ _ => rfl
  obtain ⟨τ, σ, hp⟩ := BoxBundle.exists_isProductOver
    (X := {z : (Fin W.dim → ℝ) × (ι → ℝ) | (z.1, r z.2) ∈ W.space})
    (X' := {z | (z.1, r z.2) ∈ W.wall}) (F := {y | (y, b₀) ∈ W.space})
    (F' := {y | (y, b₀) ∈ W.wall}) hI hE fun x hx => by
      obtain ⟨O, hO, τ, σ, hτ, hσ, h1, h2⟩ := h (r x) ((hrB x).1 hx)
      obtain ⟨α, β, hα, hβ, h3, h4⟩ :=
        h.fibreIso (isPreconnected_overStratum P j) ((hrB x).1 hx) hb₀
      have hU : ∀ {z : ι → ℝ}, z ∈ interior (r ⁻¹' O) ∩ univ.pi I → r z ∈ O ∩ overStratum P j :=
        fun hz => ⟨interior_subset (s := r ⁻¹' O) hz.1, (hrB _).1 hz.2⟩
      have hs : ∀ {S}, ExtendsSmoothlyOn
          (fun z : (Fin W.dim → ℝ) × (ι → ℝ) => (z.1, c z.2)) S := fun {S} =>
        .of_contDiff (contDiff_fst.prodMk (hc.comp contDiff_snd)) S
      refine ⟨interior (r ⁻¹' O), isOpen_interior,
        mem_interior_iff_mem_nhds.2 (hr.continuousAt.preimage_mem_nhds hO),
        fun z => α (τ (z.1, r z.2)), fun z => σ (β z.1, r z.2), ?_, ?_, fun z hz hzU => ?_,
        fun y hy z hz => ?_⟩
      · refine hα.comp ((ParameterSpace.isSmoothOn_iff.1 hτ).comp hs fun z hz => ?_)
          fun z hz => (h1 _ hz.1 (hU hz.2)).1
        exact ⟨hz.1, hU hz.2⟩
      · refine (ParameterSpace.isSmoothOn_iff.1 hσ).comp ((hβ.comp (.of_contDiff contDiff_fst _)
          fun z hz => hz.1).prodMk (.of_contDiff (hc.comp contDiff_snd) _)) fun z hz => ?_
        exact ⟨(h4 _ hz.1).1, hU hz.2⟩
      · have h5 := h1 _ hz (hU hzU)
        have h6 := h3 _ h5.1
        refine ⟨h6.1, ?_, h6.2.2.trans h5.2.2⟩
        exact (congrArg (fun y => σ (y, r z.2)) h6.2.1).trans h5.2.1
      · have h5 := h4 y hy
        have h6 := h2 (β y, r z) h5.1 (hU hz)
        exact ⟨h6.1, (congrArg α h6.2).trans h5.2⟩
  -- the coordinates of a parameter, and of the vertex over it
  let p : Q.Point → ι → ℝ := fun b => c' (Q.vec b)
  let v : Q.Point → Q.Point := fun b => (b.1, 1)
  have hrp : ∀ b, r (p b) = b := fun b => (congrArg Q.retract (hcc' _)).trans (Q.retract_vec b)
  have hpB : ∀ {b}, b ∈ overStratum P j → p b ∈ univ.pi I := fun {b} hb =>
    (hrB _).2 ((hrp b).symm ▸ hb)
  have hv : ∀ b, v b ∈ overStratum P j := fun _ _ => ⟨one_pos, le_rfl⟩
  have hX : ∀ {y b}, (y, b) ∈ W.space →
      (y, p b) ∈ {z : (Fin W.dim → ℝ) × (ι → ℝ) | (z.1, r z.2) ∈ W.space} := fun {y b} h =>
    (congrArg (fun b => (y, b) ∈ W.space) (hrp b)).mpr h
  have hX' : ∀ {y b}, (y, r (p b)) ∈ W.space → (y, b) ∈ W.space := fun {y b} h =>
    (congrArg (fun b => (y, b) ∈ W.space) (hrp b)).mp h
  have hwall : ∀ {y b}, (y, r (p b)) ∈ W.wall ↔ (y, b) ∈ W.wall := fun {y b} =>
    Iff.of_eq (congrArg (fun b => (y, b) ∈ W.wall) (hrp b))
  have hps : ContDiff ℝ ∞ fun z : (Fin W.dim → ℝ) × Q.Vec => p (Q.ofVec z).2 :=
    hc'.comp (Q.contDiff_vec_retract.comp contDiff_snd)
  have hvs : ContDiff ℝ ∞ fun z : (Fin W.dim → ℝ) × Q.Vec => p (v (Q.ofVec z).2) :=
    hc'.comp ((P.contDiff_vec_retract.comp (contDiff_fst.comp contDiff_snd)).prodMk
      contDiff_const)
  -- change between the fibres over two parameters
  have key : ∀ {f g : Q.Point → Q.Point} {S : Set (Q.Points W.dim)},
      (ContDiff ℝ ∞ fun z : (Fin W.dim → ℝ) × Q.Vec => p (f (Q.ofVec z).2)) →
      (ContDiff ℝ ∞ fun z : (Fin W.dim → ℝ) × Q.Vec => p (g (Q.ofVec z).2)) →
      (∀ w ∈ S, (w.1, f w.2) ∈ W.space ∧ f w.2 ∈ overStratum P j ∧ g w.2 ∈ overStratum P j) →
        Q.IsSmoothOn (fun w => σ (τ (w.1, p (f w.2)), p (g w.2))) S := by
    intro f g S hf hg hS
    refine ParameterSpace.isSmoothOn_iff.2 (hp.extendsOn_symm.comp ((hp.extendsOn.comp
      (.of_contDiff (contDiff_fst.prodMk hf) _) fun z hz =>
        ⟨hX (hS _ hz).1, hpB (hS _ hz).2.1⟩).prodMk (.of_contDiff hg _)) fun z hz =>
          ⟨?_, hpB (hS _ hz).2.2⟩)
    exact (hp.mapsTo _ (hX (hS _ hz).1) (hpB (hS _ hz).2.1)).1
  have move : ∀ {y b b'}, (y, b) ∈ W.space → b ∈ overStratum P j → b' ∈ overStratum P j →
      (σ (τ (y, p b), p b'), b') ∈ W.space ∧
        σ (τ (σ (τ (y, p b), p b'), p b'), p b) = y ∧
          ((σ (τ (y, p b), p b'), b') ∈ W.wall ↔ (y, b) ∈ W.wall) := by
    intro y b b' hy hb hb'
    obtain ⟨h1, h2, h3⟩ := hp.mapsTo _ (hX hy) (hpB hb)
    obtain ⟨h4, h5⟩ := hp.mapsTo_symm _ h1 _ (hpB hb')
    refine ⟨hX' h4, (congrArg (fun t => σ (t, p b)) h5).trans h2, ?_⟩
    refine (hwall.symm.trans ((hp.mapsTo _ h4 (hpB hb')).2.2.symm.trans ?_)).trans (h3.trans hwall)
    exact Iff.of_eq (congrArg (· ∈ {y | (y, b₀) ∈ W.wall}) h5)
  refine ⟨fun w => σ (τ (w.1, p w.2), p (v w.2)), fun w => σ (τ (w.1, p (v w.2)), p w.2),
    ?_, ?_, fun w hw hwB => move hw hwB (hv _), fun w hw hwB => ?_, fun w hw hw1 => ?_⟩
  · exact key (f := id) hps hvs fun w hw => ⟨hw.1, hw.2, hv _⟩
  · exact key (g := id) hvs hps fun w hw => ⟨hw.1, hv _, hw.2⟩
  · exact ⟨(move hw (hv _) hwB).1, (move hw (hv _) hwB).2.1⟩
  · have e : v w.2 = w.2 := Prod.ext rfl hw1.symm
    simp only [e]
    exact (hp.mapsTo _ (hX hw) (hpB (e ▸ hv w.2))).2.1

end FramedFamily

end HigherFusion

end
