/-
The index of real one-forms on bordisms which are cut along a slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Cut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.FormIndex

/-!
# The index of real one-forms on parts of a four-manifold

The index of real one-forms on a bordism does not depend on the numbering of its ends.  If a part of
a four-manifold with one incoming and one outgoing end is cut along a slice, its index is the sum of
those of the two halves.

## Main definition

* `FurtherProofs.InstantonKnot.Bordism.Model.reindex`: models for other numberings of the ends.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.hasFormIndex_reindex_iff`: other numberings of the ends.
* `FurtherProofs.InstantonKnot.Bordism.IsEmbedded.hasFormIndex_add`: parts of a four-manifold.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

open Join

section Reindex

variable {ι κ ι' κ' : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'} {k : ℤ}

/-- The same metric and connection, for the ends numbered in another way. -/
def Model.reindex (m : X.Model) (e : ι' ≃ ι) (e' : κ' ≃ κ) : (X.reindex e e').Model where
  frame := m.frame
  bundle := m.bundle
  agreesAlong := m.agreesAlong
  ends :=
    { endAt := Sum.rec (fun i => m.ends.endAt (.inl (e i))) fun k => m.ends.endAt (.inr (e' k))
      sign_mul_self := Sum.rec (fun i => m.ends.sign_mul_self (.inl (e i)))
        fun k => m.ends.sign_mul_self (.inr (e' k))
      time := m.ends.time
      isEndSystem := by
        have h := m.ends.isEndSystem.comp (e.sumCongr e').bijective
        refine Eq.mp (congrArg _ (funext ?_)) h
        rintro (i | k) <;> rfl }
  exists_incoming i := m.exists_incoming (e i)
  exists_outgoing k := m.exists_outgoing (e' k)

/-- A model for one numbering is a model for the other. -/
private theorem HasFormIndex.of_reindex {e : ι' ≃ ι} {e' : κ' ≃ κ}
    (h : (X.reindex e e').HasFormIndex k) : X.HasFormIndex k := by
  intro m
  obtain ⟨δ₀, hδ₀, h1⟩ := h (m.reindex e e')
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' φ hφ ⟨R, hR⟩ => h1 δ hδ hδ' φ hφ ⟨R, ?_⟩⟩
  exact Sum.rec (fun i => hR (.inl (e i))) fun k => hR (.inr (e' k))

/-- The index does not depend on the numbering of the ends. -/
theorem hasFormIndex_reindex_iff {e : ι' ≃ ι} {e' : κ' ≃ κ} :
    (X.reindex e e').HasFormIndex k ↔ X.HasFormIndex k := by
  refine ⟨.of_reindex, fun h => .of_reindex (e := e.symm) (e' := e'.symm) ?_⟩
  change (X.reindex (e.symm.trans e) (e'.symm.trans e')).HasFormIndex k
  rwa [e.symm_trans_self, e'.symm_trans_self]

/-- Each bordism comes from one whose ends have other numbers. -/
theorem exists_reindex_eq {M : ι' → FloerSlice} {M' : κ' → FloerSlice} (e : ι ≃ ι') (e' : κ ≃ κ')
    (X : Bordism (fun i => M (e i)) fun k => M' (e' k)) :
    ∃ Y : Bordism M M', Y.reindex e e' = X := by
  obtain ⟨N, rfl⟩ : ∃ N : ι → FloerSlice, M = fun i => N (e.symm i) := ⟨fun i => M (e i), by simp⟩
  obtain ⟨N', rfl⟩ : ∃ N' : κ → FloerSlice, M' = fun k => N' (e'.symm k) :=
    ⟨fun k => M' (e' k), by simp⟩
  have h (g : ι ≃ ι) (g' : κ ≃ κ) (hg : g = .refl ι) (hg' : g' = .refl κ)
      (X : Bordism (fun i => N (g i)) fun k => N' (g' k)) :
      ∃ Y : Bordism N N', Y.reindex g g' = X := by
    subst hg hg'
    exact ⟨X, rfl⟩
  obtain ⟨Y, hY⟩ := h _ _ e.self_trans_symm e'.self_trans_symm X
  exact ⟨Y.reindex e.symm e'.symm, hY⟩

end Reindex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A B C : FloerSlice}
  {U V W : Set M}

/-- **The index of a part of a four-manifold** which is cut along a slice. -/
theorem IsEmbedded.hasFormIndex_add {X : Bordism (fun _ : Unit => A) fun _ : Unit => C}
    {L : Bordism (fun _ : Unit => A) fun _ : Unit => B}
    {R : Bordism (fun _ : Unit => B) fun _ : Unit => C}
    {e : OpenPartialHomeomorph (ℝ × A.Space) M} {c : OpenPartialHomeomorph (ℝ × B.Space) M}
    {e' : OpenPartialHomeomorph (ℝ × C.Space) M} {a b b'}
    (hX : X.IsEmbedded F W (fun _ => e) (fun _ => e') a)
    (hL : L.IsEmbedded F U (fun _ => e) (fun _ => lateEnd c) b)
    (hR : R.IsEmbedded F V (fun _ => earlyEnd c) (fun _ => e') b') (hUV : Disjoint U V)
    (hUW : U ⊆ W) (hVW : V ⊆ W) (hW : W \ (U ∪ V) = range fun y => c (0, y))
    (hs : c.source = Ioo (-1) 1 ×ˢ univ) (hc : B.bundle.cylinder.AgreesAlong F.toMetricBundle c)
    {k k' : ℤ} (hk : L.HasFormIndex k) (hk' : R.HasFormIndex k') : X.HasFormIndex (k + k') := by
  let s : Unit ≃ Unit ⊕ Empty := (Equiv.sumEmpty _ _).symm
  let s' : Unit ≃ Empty ⊕ Unit := (Equiv.emptySum _ _).symm
  obtain ⟨X, rfl⟩ := exists_reindex_eq (M := Sum.elim (fun _ => A) Empty.elim)
    (M' := Sum.elim Empty.elim fun _ => C) s s' X
  obtain ⟨L, rfl⟩ := exists_reindex_eq (M := Sum.elim (fun _ => A) Empty.elim)
    (M' := Sum.elim Empty.elim fun _ => B) s s' L
  obtain ⟨R, rfl⟩ := exists_reindex_eq (M := Sum.elim Empty.elim fun _ => B)
    (M' := Sum.elim (fun _ => C) Empty.elim) s' s R
  have : Nonempty L.Space := ⟨L.outgoing (.inr ()) (1, Classical.arbitrary B.Space)⟩
  have : Nonempty R.Space := ⟨R.incoming (.inr ()) (1, Classical.arbitrary B.Space)⟩
  have h := IsEmbedded.isComposite (X := X) (L := L) (R := R) (c := fun _ => c)
    (c' := fun k => k.elim) (e := Sum.rec (fun _ => e) fun k => k.elim)
    (e' := Sum.rec (fun k => k.elim) fun _ => e')
    ⟨hX.source_eq, hX.target_eq, hX.agreesAlong, Sum.rec hX.incoming fun k => k.elim,
      Sum.rec (fun k => k.elim) hX.outgoing⟩
    ⟨hL.source_eq, hL.target_eq, hL.agreesAlong, Sum.rec hL.incoming fun k => k.elim,
      Sum.rec (fun k => k.elim) hL.outgoing⟩
    ⟨hR.source_eq, hR.target_eq, hR.agreesAlong, Sum.rec (fun k => k.elim) hR.incoming,
      Sum.rec hR.outgoing fun k => k.elim⟩
    hUV hUW hVW (by rwa [iUnion_const, iUnion_of_empty, union_empty]) (fun _ => hs)
    (fun k => k.elim) (fun _ => hc) (fun k => k.elim) fun i j hij => by
      rcases i with i | i <;> rcases j with j | j
      exacts [absurd rfl hij, j.elim, i.elim, i.elim]
  exact hasFormIndex_reindex_iff.2 (h.hasFormIndex_add (hasFormIndex_reindex_iff.1 hk)
    (hasFormIndex_reindex_iff.1 hk'))

end FurtherProofs.InstantonKnot.Bordism
