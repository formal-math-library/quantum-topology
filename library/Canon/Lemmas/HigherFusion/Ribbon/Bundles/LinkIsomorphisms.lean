import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Links
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.SmoothExtension
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Operators

/-!
# Isomorphisms of constructible bundles keep the condition on the link maps

Two isomorphic families of manifolds with walls are fibre bundles together, also if the isomorphism
covers a smooth map of the bases.  So if the link maps of a family of constructible bundles are
constructible bundles, those of every isomorphic family are such.

## Main results

* `HigherFusion.FramedFamily.IsFibreBundle.transport`: fibre bundles and isomorphisms of the fibres.
* `HigherFusion.ConstructibleBundle.Chain.hasConstructibleLinks`: the condition on the link maps and
  isomorphisms of constructible bundles.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube isSmooth_fst isSmooth_snd)
open Region (face lower)

variable {P Q Q' : ParameterSpace} {a n : ℕ}

namespace ParameterSpace

/-- The positions depend smoothly on the points. -/
theorem isSmoothOn_fst {N : ℕ} (S : Set (Q.Points N)) : Q.IsSmoothOn Prod.fst S :=
  fun _ _ => ⟨Prod.fst, .of_forall fun _ => contDiffAt_fst, .of_forall fun _ => rfl⟩

/-- Smooth maps of the parameters depend smoothly on the points. -/
theorem IsSmooth.isSmoothOn {g : Q'.Point → Q.Point} (hg : IsSmooth g) {N : ℕ}
    (S : Set (Q'.Points N)) : Q'.IsSmoothOn (fun w => Q.vec (g w.2)) S :=
  isSmoothOn_iff.2 (.of_contDiff (ContDiff.comp (g := fun v => Q.vec (g (Q'.retract v))) hg
    contDiff_snd) _)

/-- Pairs of smooth functions are smooth. -/
theorem IsSmoothOn.prodMk {N : ℕ} {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Q.Points N → F}
    {g : Q.Points N → G} {S : Set (Q.Points N)} (hf : Q.IsSmoothOn f S) (hg : Q.IsSmoothOn g S) :
    Q.IsSmoothOn (fun w => (f w, g w)) S :=
  isSmoothOn_iff.2 ((isSmoothOn_iff.1 hf).prodMk (isSmoothOn_iff.1 hg))

/-- Composites of smooth functions of points with parameters. -/
theorem IsSmoothOn.comp {N N' : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Q.Points N → F} {T : Set (Q.Points N)} (hf : Q.IsSmoothOn f T)
    {S : Set (Q'.Points N')} {a : Q'.Points N' → Fin N → ℝ} (ha : Q'.IsSmoothOn a S)
    {g : Q'.Points N' → Q.Point} (hg : Q'.IsSmoothOn (fun w => Q.vec (g w)) S)
    (h : ∀ w ∈ S, (a w, g w) ∈ T) : Q'.IsSmoothOn (fun w => f (a w, g w)) S := by
  rw [isSmoothOn_iff] at *
  have e (v) :
      Q.ofVec (a (Q'.ofVec v), Q.vec (g (Q'.ofVec v))) = (a (Q'.ofVec v), g (Q'.ofVec v)) :=
    Q.ofVec_toVec (a (Q'.ofVec v), g (Q'.ofVec v))
  refine (hf.comp (ha.prodMk hg) fun v hv => ?_).congr fun v _ => congrArg f (e v).symm
  exact (congrArg (· ∈ T) (e v)).mpr (h _ hv)

end ParameterSpace

/-- Fibre bundles pull back along maps of the parameters that are smooth on the base, up to
isomorphisms of the fibres. -/
theorem FramedFamily.IsFibreBundle.transport {V : FramedFamily Q} {V' : FramedFamily Q'}
    {B : Set Q.Point} {B' : Set Q'.Point} (h : V.IsFibreBundle B) {g : Q'.Point → Q.Point}
    (hg : ∀ N, Q'.IsSmoothOn (N := N) (fun w => Q.vec (g w.2)) {w | w.2 ∈ B'}) (hB : MapsTo g B' B)
    {φ : Q'.Points V'.dim → Fin V.dim → ℝ} (hφ : Q'.IsSmoothOn φ {w ∈ V'.space | w.2 ∈ B'})
    {χ : Q'.Points V.dim → Fin V'.dim → ℝ}
    (hχ : Q'.IsSmoothOn χ {w | (w.1, g w.2) ∈ V.space ∧ w.2 ∈ B'})
    (h₁ : ∀ w ∈ V'.space, w.2 ∈ B' → (φ w, g w.2) ∈ V.space ∧ χ (φ w, w.2) = w.1 ∧
      ((φ w, g w.2) ∈ V.wall ↔ w ∈ V'.wall))
    (h₂ : ∀ w, (w.1, g w.2) ∈ V.space → w.2 ∈ B' → (χ w, w.2) ∈ V'.space ∧ φ (χ w, w.2) = w.1) :
    V'.IsFibreBundle B' := by
  intro b hb
  obtain ⟨O, hO, τ, σ, hτ, hσ, hτ', hσ'⟩ := h (g b) (hB hb)
  have hc : ContinuousWithinAt g B' b := by
    have := (Q.continuous_retract.comp_continuousOn (hg 0).continuousOn).comp
      (f := fun b => (0, b)) (s := B') (by fun_prop) fun b hb => hb
    simpa only [Function.comp_def, Q.retract_vec] using this b hb
  obtain ⟨O', hO', hOO⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hc hO)
  have hst (N : ℕ) : Q'.IsSmoothOn (N := N) (fun _ => Q'.vec b) {w | w.2 ∈ B'} :=
    fun _ _ => ⟨_, .of_forall fun _ => contDiffAt_const, .of_forall fun _ => rfl⟩
  have hid (S : Set (Q'.Points V'.dim)) : Q'.IsSmoothOn Prod.fst S :=
    fun _ _ => ⟨Prod.fst, .of_forall fun _ => contDiffAt_fst, .of_forall fun _ => rfl⟩
  have hvec (S : Set (Q'.Points V'.dim)) : Q'.IsSmoothOn (fun w => Q'.vec w.2) S :=
    fun _ _ => ⟨Prod.snd, .of_forall fun _ => contDiffAt_snd, .of_forall fun _ => rfl⟩
  have h₁' {w} (hw : w ∈ V'.space) (hwO : w.2 ∈ O' ∩ B') := hτ' _ (h₁ w hw hwO.2).1
    ⟨hOO hwO, hB hwO.2⟩
  have h₂' {w : Q'.Points V'.dim} (hw : (w.1, b) ∈ V'.space) (hwO : w.2 ∈ O' ∩ B') :=
    hσ' (φ (w.1, b), g w.2) (h₁ _ hw hb).1 ⟨hOO hwO, hB hwO.2⟩
  refine ⟨O', hO', fun w => χ (τ (φ w, g w.2), b), fun w => χ (σ (φ (w.1, b), g w.2), w.2),
    ?_, ?_, fun w hw hwO => ?_, fun w hw hwO => ?_⟩
  · exact hχ.comp (hτ.comp (hφ.mono fun w hw => ⟨hw.1, hw.2.2⟩) ((hg _).mono fun w hw => hw.2.2)
      fun w hw => ⟨(h₁ w hw.1 hw.2.2).1, hOO hw.2, hB hw.2.2⟩) ((hst _).mono fun w hw => hw.2.2)
        fun w hw => ⟨(h₁' hw.1 hw.2).1, hb⟩
  · refine hχ.comp (hσ.comp (hφ.comp (a := Prod.fst) (g := fun _ => b) (hid _)
      ((hst _).mono fun w hw => hw.2.2) fun w hw => ⟨hw.1, hb⟩) ((hg _).mono fun w hw => hw.2.2)
        fun w hw => ⟨(h₁ _ hw.1 hb).1, hOO hw.2, hB hw.2.2⟩) (hvec _)
          fun w hw => ⟨(h₂' hw.1 hw.2).1, hw.2.2⟩
  · have h := h₁' hw hwO
    have h' := h₂ (_, b) h.1 hb
    refine ⟨h'.1, ?_, ?_⟩
    · simp only [h'.2, h.2.1]
      exact (h₁ w hw hwO.2).2.1
    · rw [← (h₁ _ h'.1 hb).2.2, ← (h₁ w hw hwO.2).2.2, ← h.2.2]
      simp only [h'.2]
  · have h := h₂' hw hwO
    have h' := h₂ (_, w.2) h.1 hwO.2
    refine ⟨h'.1, ?_⟩
    simp only [h'.2, h.2]
    exact (h₁ _ hw hb).2.1

open ParameterSpace (isSmoothOn_fst) in
/-- **Isomorphic bundles satisfy the condition on the link maps together.** -/
theorem ConstructibleBundle.Chain.hasConstructibleLinks [FiniteDimensional ℝ P.Vec]
    (c : Chain P a n) {d e : Fin (a + 1)} (h : (c.bundle d).HasConstructibleLinks) :
    (c.bundle e).HasConstructibleLinks := by
  intro i j hij p Z
  have hs (d e : Fin (a + 1)) (i : Fin (n + 1)) :
      (P.prod (cube i)).IsSmoothOn (c.iso d e i) ((c.bundle d).unzip i).space :=
    (FramedFamily.isSmoothOn ((c.bundle d).isManifold i).exists_isChartAt (r := id) Subset.rfl
      (P.prod (cube i)).contDiff_vec_retract (mapsTo_id _) (fun _ _ => rfl)
        (c.isFramedMap d e i).contDiffOn).mono
        fun w hw => ⟨hw, ((c.bundle d).isManifold i).mem_base hw⟩
  have inv (d e : Fin (a + 1)) (j : Fin (n + 1)) {w} (hw : w ∈ ((c.bundle d).unzip j).space) :
      c.iso e d j (c.iso d e j w, w.2) = w.1 := (c.trans d e d j w hw).1.trans (c.refl d j w hw).1
  have hmem (d e : Fin (a + 1)) (j : Fin (n + 1)) {w} (hw : w ∈ ((c.bundle d).unzip j).space) :
      (c.iso d e j w, w.2) ∈ ((c.bundle e).unzip j).space :=
    (c.isFramedMap d e j).mapsTo w hw (((c.bundle d).isManifold j).mem_base hw)
  have hwall' (d e : Fin (a + 1)) (j : Fin (n + 1)) {w} (hw : w ∈ ((c.bundle d).unzip j).wall) :
      (c.iso d e j w, w.2) ∈ ((c.bundle e).unzip j).wall :=
    ((c.isFramedMap d e j).wall w hw
      (((c.bundle d).isManifold j).mem_base (((c.bundle d).isManifold j).subset hw))).1
  have hwall (d e : Fin (a + 1)) (j : Fin (n + 1)) {w} (hw : w ∈ ((c.bundle d).unzip j).space) :
      (c.iso d e j w, w.2) ∈ ((c.bundle e).unzip j).wall ↔ w ∈ ((c.bundle d).unzip j).wall :=
    ⟨fun h => (congrArg (fun y => (y, w.2) ∈ ((c.bundle d).unzip j).wall) (inv d e j hw)).mp
      (hwall' e d j h), hwall' d e j⟩
  have key {B' : Set ((cube ((c.bundle e).unzip i).dim).prod (P.prod (cube j))).Point}
      {B : Set ((cube ((c.bundle d).unzip i).dim).prod (P.prod (cube j))).Point}
      (H : (((c.bundle d).unzip j).fibres ((c.bundle d).link i j hij)).IsFibreBundle B)
      (hB' : ∀ z ∈ B', (z.1, z.2.1, lower hij z.2.2) ∈ ((c.bundle e).unzip i).space ∧
        z.2.2 ∈ face i j)
      (hB : ∀ z ∈ B', (c.iso e d i (z.1, z.2.1, lower hij z.2.2), z.2) ∈ B) :
      (((c.bundle e).unzip j).fibres ((c.bundle e).link i j hij)).IsFibreBundle B' := by
    let Q' := (cube ((c.bundle e).unzip i).dim).prod (P.prod (cube j))
    have hw (S : Set (Q'.Points ((c.bundle d).unzip j).dim)) := isSmoothOn_fst S
    have hw' (S : Set (Q'.Points ((c.bundle e).unzip j).dim)) := isSmoothOn_fst S
    refine H.transport (g := fun z => (c.iso e d i (z.1, z.2.1, lower hij z.2.2), z.2))
      (φ := fun w => c.iso e d j (w.1, w.2.2)) (χ := fun w => c.iso d e j (w.1, w.2.2)) ?_ hB
        ((hs e d j).comp (hw' _) (isSmooth_snd.isSmoothOn _) fun w hw => hw.1.1)
          ((hs d e j).comp (hw _) (isSmooth_snd.isSmoothOn _) fun w hw => hw.1.1)
            (fun w hw hwB => ?_) fun w hw hwB => ?_
    · intro N
      have h := (hs e d i).comp (Q' := Q') (S := {w : Q'.Points N | w.2 ∈ B'})
        (a := fun w => w.2.1) (g := fun w => Prod.map id (lower hij) w.2.2)
        (isSmooth_fst.isSmoothOn _) (((Region.isSmooth_lower hij).comp isSmooth_snd).isSmoothOn _)
        fun w hw => (hB' _ hw).1
      exact h.prodMk (isSmooth_snd.isSmoothOn _)
    · have hl := (c.link e d i j hij (w.1, w.2.2) hw.1 (hB' _ hwB).2).1
      rw [hw.2] at hl
      exact ⟨⟨hmem e d j hw.1, hl⟩, inv e d j hw.1, (and_iff_left hl).trans
        ((hwall e d j hw.1).trans (and_iff_left hw.2).symm)⟩
    · have hl := (c.link d e i j hij (w.1, w.2.2) hw.1 (hB' _ hwB).2).1
      rw [hw.2] at hl
      exact ⟨⟨hmem d e j hw.1, hl.trans (inv e d i (hB' _ hwB).1)⟩, inv d e j hw.1⟩
  exact ⟨key (h i j hij p Z).1 (fun z hz => ⟨((c.bundle e).isManifold i).subset hz.1, hz.2.2.1⟩)
      fun z hz => ⟨hwall' e d i hz.1, hz.2⟩,
    key (h i j hij p Z).2 (fun z hz => ⟨hz.1.1, hz.2.2.1⟩) fun z hz =>
      ⟨⟨hmem e d i hz.1.1, mt (hwall e d i hz.1.1).1 hz.1.2⟩, hz.2⟩⟩

end HigherFusion

end
