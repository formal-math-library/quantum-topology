/-
Orienting two-forms on parts of four-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.PulledForms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitCounts

/-!
# Orienting two-forms on parts

A two-form on a four-orbifold gives two-forms on the bordisms which are parts of it.  Those of two
parts are pull-backs of each other along the map between them.

## Main definitions

* `FurtherProofs.Orbifold.FloerSlice.Symmetry.IsFormNear S T f a p`: the pull-back of `a` along
  the map `f` of the cylinder is the two-form of the slice near `p`.
* `FurtherProofs.Orbifold.Bordism.OrientingForm.IsFrom w T j a`: the two-form `w` is the pull-back
  of `a`.

## Main results

* `FurtherProofs.Orbifold.IsPulledBackAt.symm`: inverse maps.
* `FurtherProofs.Orbifold.Bordism.IsPart.exists_orientingForm`: **two-forms on parts.**
-/

open scoped Manifold Topology Quaternion
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [OrbifoldSpace I' M'] {T : MetricFrame I M 4}
  {T' : MetricFrame I' M' 4} {a : M → Matrix (Fin 4) (Fin 4) ℝ}

/-- The pull-back along the inverse map. -/
theorem IsPulledBackAt.symm [I.Boundaryless] {j : OpenPartialHomeomorph M' M} {x : M'}
    {b : M' → Matrix (Fin 4) (Fin 4) ℝ} (h : IsPulledBackAt T' T j a x (b x)) (hx : x ∈ j.source)
    (hj : T'.IsPositive T j) (ha : T.IsOrientingForm a) :
    IsPulledBackAt T T' j.symm b (j x) (a (j x)) := by
  have h1 : IsPulledBackAt T T (.refl M) a (j x) (a (j x)) :=
    (MetricBundle.trivial T ℝ).isIdentification_refl.toIsIdentification.isPulledBackAt (mem_univ _)
  have h2 : j.symm (j x) = x := j.left_inv hx
  refine (h1.congr (j' := j.symm.trans j) ⟨j.map_source hx, (congrArg (· ∈ j.source) h2).mpr hx⟩
    ?_).of_trans (h2.symm ▸ h) (j.map_source hx) hj.symm hj ha
  filter_upwards [j.open_target.mem_nhds (j.map_source hx)] with z hz using j.right_inv hz

namespace FloerSlice.Symmetry

variable {N : FloerSlice} (S : N.Symmetry)

/-- If the map `f` is an embedding near the point `p` of the cylinder and keeps the orientation,
then the pull-back of the two-form `a` is there the dual of the one-form of the slice, up to a
positive factor. -/
def IsFormNear (T : MetricFrame I M 4) (f : ℝ × N.Space → M) (a : M → Matrix (Fin 4) (Fin 4) ℝ)
    (p : ℝ × N.Space) : Prop :=
  ∀ j : OpenPartialHomeomorph (ℝ × N.Space) M, p ∈ j.source → j =ᶠ[𝓝 p] f →
    N.frame.cylinder.IsPositive T j → S.IsFormAt T j a p

variable {S} {f g : ℝ × N.Space → M} {p : ℝ × N.Space}

theorem IsFormNear.congr (h : S.IsFormNear T f a p) (hfg : f =ᶠ[𝓝 p] g) : S.IsFormNear T g a p :=
  fun j hp hj => h j hp (hj.trans hfg.symm)

theorem IsFormNear.comp {f : ℝ × N.Space → M'} {b : M' → Matrix (Fin 4) (Fin 4) ℝ}
    (h : S.IsFormNear T' f b p) {i : OpenPartialHomeomorph M' M} (hf : ContinuousAt f p)
    (hp : f p ∈ i.source) (hi : T'.IsPositive T i)
    (hb : IsPulledBackAt T' T i a (f p) (b (f p))) : S.IsFormNear T (i ∘ f) a p := by
  intro j hpj hj hjT
  have h1 : ∀ᶠ q in 𝓝 p, i.symm (j q) = f q := by
    filter_upwards [hj, hf.eventually_mem (i.open_source.mem_nhds hp)] with q hq hq'
    rw [hq]
    exact i.left_inv hq'
  have h2 : j p ∈ i.target := by
    rw [hj.self_of_nhds]
    exact i.map_source hp
  obtain ⟨c, hc, h3⟩ := h (j.trans i.symm) ⟨hpj, h2⟩ h1 (hjT.trans hi.symm)
  refine ⟨c, ?_, h3⟩
  have h4 : (j.trans i.symm) p = f p := h1.self_of_nhds
  refine (hc.trans (j := i) (h4.symm ▸ hb)).congr hpj ?_
  filter_upwards [j.continuousAt hpj |>.eventually_mem (i.open_target.mem_nhds h2)] with q hq
    using (i.right_inv hq).symm

/-- The time may be moved. -/
theorem IsFormNear.translate {c : ℝ} (h : S.IsFormNear T f a (p.1 + c, p.2)) :
    S.IsFormNear T (fun q => f (q.1 + c, q.2)) a p := by
  intro j hp hj hjT
  have h0 := N.frame.isIdentification_translate c
  set τ := InstantonKnot.translate N.Space c
  have h1 : τ.symm (p.1 + c, p.2) = p := τ.left_inv (mem_univ p)
  obtain ⟨b, hb, h2⟩ := h (τ.symm.trans j) ⟨mem_univ _,
      (congrArg (· ∈ j.source) h1).mpr hp⟩ (by
      have h3 := τ.symm.continuousAt (mem_univ (p.1 + c, p.2))
      rw [ContinuousAt, h1] at h3
      filter_upwards [h3.eventually hj] with q hq
      exact hq.trans (congrArg f (τ.right_inv (mem_univ q))))
    (h0.isPositive.symm.trans hjT)
  refine ⟨b, (((h0.isPulledBackAt (a := fun _ => b) (mem_univ p)).trans hb).congr hp ?_), h2⟩
  exact .of_forall fun q => (congrArg j (τ.left_inv (mem_univ q))).symm

end FloerSlice.Symmetry

namespace Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'}
  {S : ∀ i, (N i).Symmetry} {S' : ∀ k, (N' k).Symmetry}

/-- The two-form is the pull-back of `a` along `j`, up to positive factors. -/
def OrientingForm.IsFrom (w : X.OrientingForm S S') (T : MetricFrame I M 4)
    (j : OpenPartialHomeomorph X.Space M) (a : M → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ x ∈ j.source, IsPulledBackAt X.frame T j a x (w.toFun x)

section

variable {M : Type} [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {a : M → Matrix (Fin 4) (Fin 4) ℝ}
  {U : Set M} {e : ∀ i, ℝ × (N i).Space → M} {e' : ∀ k, ℝ × (N' k).Space → M}
  {m : ∀ i, ℝ × (N i).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {m' : ∀ k, ℝ × (N' k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {j : OpenPartialHomeomorph X.Space M} {R : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **A two-form on a four-orbifold** gives one on a part of it, if it is that of the slices near
the ends. -/
theorem IsPart.exists_orientingForm (h : X.IsPart F U e e' m m' j R) (ha : T.IsOrientingForm a)
    (he : ∀ i, ∃ r, ∀ p, p.1 < -r → (S i).IsFormNear T (e i) a p)
    (he' : ∀ k, ∃ r, ∀ p, r < p.1 → (S' k).IsFormNear T (e' k) a p) :
    ∃ w : X.OrientingForm S S', w.IsFrom T j a := by
  obtain ⟨b, hb, hb'⟩ := h.isPositive.exists_isPulledBackAt h.source_eq ha
  have key {N : FloerSlice} {S : N.Symmetry} {i : OpenPartialHomeomorph (ℝ × N.Space) X.Space}
      (hi : N.frame.cylinder.IsPositive X.frame i) {f : ℝ × N.Space → M} {p : ℝ × N.Space}
      (hp : p ∈ i.source) (hf : ∀ᶠ q in 𝓝 p, j (i q) = f q) (h1 : S.IsFormNear T f a p) :
      S.IsFormAt X.frame i b p := by
    obtain ⟨c, hc, h2⟩ := h1 (i.trans j) ⟨hp, h.source_eq.ge trivial⟩ hf (hi.trans h.isPositive)
    exact ⟨c, hc.of_trans (hb' _) hp hi h.isPositive ha, h2⟩
  refine ⟨⟨b, hb, fun i => ?_, fun k => ?_⟩, fun x _ => hb' x⟩
  · obtain ⟨r, hr⟩ := he i
    refine ⟨max r 1, fun p hp => key (X.agreesAlong_incoming i).isPositive
      ((X.source_incoming i).ge ?_) ?_ (hr p ?_)⟩
    · exact hp.trans_le (by linarith [le_max_right r 1])
    · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with q hq
      exact h.incoming i q (lt_of_lt_of_le hq (neg_le_neg (le_max_right r 1)))
    · exact hp.trans_le (neg_le_neg (le_max_left r 1))
  · obtain ⟨r, hr⟩ := he' k
    refine ⟨max r 1, fun p hp => key (X.agreesAlong_outgoing k).isPositive
      ((X.source_outgoing k).ge ?_) ?_ (hr p ?_)⟩
    · exact one_pos.trans ((le_max_right r 1).trans_lt hp)
    · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
      exact h.outgoing k q ((le_max_right r 1).trans_lt hq)
    · exact (le_max_left r 1).trans_lt hp

/-- The two-form far out on an incoming end of a part. -/
theorem OrientingForm.IsFrom.isFormNear_incoming {w : X.OrientingForm S S'} (hw : w.IsFrom T j a)
    (h : X.IsPart F U e e' m m' j R) (i : ι) :
    ∃ r, ∀ p, p.1 < -r → (S i).IsFormNear T (e i) a p := by
  obtain ⟨r, hr⟩ := w.exists_incoming i
  refine ⟨max r 1, fun p hp g hpg hg _ => ?_⟩
  obtain ⟨b, hb, h1⟩ := hr p (hp.trans_le (neg_le_neg (le_max_left r 1)))
  refine ⟨b, (hb.trans (hw _ (h.source_eq.ge trivial))).congr hpg ?_, h1⟩
  filter_upwards [hg, (isOpen_lt continuous_fst continuous_const).mem_nhds hp] with q hq hq'
  exact hq.trans (h.incoming i q (lt_of_lt_of_le hq' (neg_le_neg (le_max_right r 1)))).symm

/-- The two-form far out on an outgoing end of a part. -/
theorem OrientingForm.IsFrom.isFormNear_outgoing {w : X.OrientingForm S S'} (hw : w.IsFrom T j a)
    (h : X.IsPart F U e e' m m' j R) (k : κ) :
    ∃ r, ∀ p, r < p.1 → (S' k).IsFormNear T (e' k) a p := by
  obtain ⟨r, hr⟩ := w.exists_outgoing k
  refine ⟨max r 1, fun p hp g hpg hg _ => ?_⟩
  obtain ⟨b, hb, h1⟩ := hr p ((le_max_left r 1).trans_lt hp)
  refine ⟨b, (hb.trans (hw _ (h.source_eq.ge trivial))).congr hpg ?_, h1⟩
  filter_upwards [hg, (isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq hq'
  exact hq.trans (h.outgoing k q ((le_max_right r 1).trans_lt hq')).symm

end

variable {ι₁ κ₁ : Type} {N₁ : ι₁ → FloerSlice} {N₁' : κ₁ → FloerSlice} {X₁ : Bordism N₁ N₁'}
  {S₁ : ∀ i, (N₁ i).Symmetry} {S₁' : ∀ k, (N₁' k).Symmetry}

/-- Two-forms which come from the same one are pull-backs of each other. -/
theorem OrientingForm.IsFrom.isPullback {w : X.OrientingForm S S'} {w₁ : X₁.OrientingForm S₁ S₁'}
    {j : OpenPartialHomeomorph X.Space M} {j₁ : OpenPartialHomeomorph X₁.Space M}
    (h : w.IsFrom T j a) (h₁ : w₁.IsFrom T j₁ a) (ha : T.IsOrientingForm a)
    {i : OpenPartialHomeomorph X.Space X₁.Space} (hi : X.frame.IsPositive X₁.frame i)
    (hj₁ : X₁.frame.IsPositive T j₁) (hij : ∀ x ∈ i.source, x ∈ j.source ∧ i x ∈ j₁.source ∧
      j₁ (i x) = j x) : w.IsPullback w₁ i := fun x hx => by
  refine ((h x (hij x hx).1).congr (j' := i.trans j₁) ⟨hx, (hij x hx).2.1⟩ ?_).of_trans
    (h₁ _ (hij x hx).2.1) hx hi hj₁ ha
  filter_upwards [i.open_source.mem_nhds hx] with z hz using (hij z hz).2.2

end Bordism

end FurtherProofs.Orbifold
