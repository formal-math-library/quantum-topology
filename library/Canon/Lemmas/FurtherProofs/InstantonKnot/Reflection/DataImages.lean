/-
Images of metrics and perturbations under a symmetry.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.PathCalculus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Regular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.PerturbationCut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.NumberSign

/-!
# Images of data

A symmetry of a four-manifold with ends moves the points of a compact set alone.  A metric, together
with a term off this set, is carried back to another metric with the same term.  The images of
regular data are regular, and their numbers of solutions differ by the sign of the symmetry.  So the
image of a path between two data is a path between their images.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTermOff F K τ`: the term `τ` vanishes on `K`
  and does not depend on the connection there.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSymmetry.image`: the image of a metric and a
  term.

## Main results

* `FurtherProofs.InstantonKnot.Family.IsOver.exists_isOff`: perturbations are cut off.
* `FurtherProofs.InstantonKnot.Family.IsRegularIn.exists_image`: images of regular families.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SignSystem.number_eq_mul`: the numbers.
* `FurtherProofs.InstantonKnot.Bordism.IsPathNumber.image`: **images of paths**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The term `τ` vanishes on `K` and does not depend on the connection there. -/
structure QuaternionBundle.IsTermOff (F : QuaternionBundle T) (K : Set M)
    (τ : (M → FormSpace) → M → FormSpace) : Prop where
  eq_zero (A : M → FormSpace) {x : M} : x ∈ K → τ A x = 0
  congr {A B : M → FormSpace} : F.IsConnection A → F.IsConnection B → (∀ x ∉ K, A x = B x) →
    τ A = τ B

/-- **The image** of a metric and of a term off `C` under a symmetry.  The metric is carried back
and the term is the same. -/
def QuaternionBundle.IsSymmetry.image {r : Equiv.Perm M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : Set M}
    (h : F.IsSymmetry (fun _ : ℝ => r) (fun _ => U) C)
    (z : T.Stretch × ((M → FormSpace) → M → FormSpace)) :
    T.Stretch × ((M → FormSpace) → M → FormSpace) :=
  (z.1.comap (h.contMDiff_apply 0) (h.det_derivMatrix_pos 0), z.2)

private theorem Family.problem_eq {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {P P' : Family F Λ} (h : ∀ l, P.AgreesAt l P' l) (c : Λ → (M → FormSpace) → Φ) :
    P.problem c = P'.problem c :=
  congrArg₂ (fun g t => (⟨g, t, c⟩ : Problem F.theory Λ Φ)) (funext fun l => (h l).1)
    (funext fun l => (h l).2)

variable [T2Space M] [SigmaCompactSpace M] {C K : Set M}

section Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {Q : Perturbation F}

/-- **Families with terms off a neighbourhood of `C`** coincide with families all of whose
perturbations are off `C`. -/
theorem Family.IsOver.exists_isOff {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {P : Family F Λ} (hP : P.IsOver W Q)
    (hPK : ∀ l, ∃ τ, F.IsTermOff K τ ∧ ∀ A, F.IsConnection A → P.term l A = τ A)
    (hQ : Disjoint Q.support K) (hC : IsClosed C) (hCK : C ⊆ interior K) :
    ∃ P' : Family F Λ, P'.IsOver W Q ∧ P'.IsOff C ∧ ∀ l, P'.metric l = P.metric l ∧
      ∀ A, (∀ x ∈ K, P.term l A x = 0) → P'.term l A = P.term l A := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨L, hL, hKL, hLC⟩ := exists_compact_between (P.isCompact_core.diff isOpen_interior)
    hC.isOpen_compl fun x (hx : x ∈ P.core \ interior K) h => hx.2 (hCK h)
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤)
    (P.isCompact_core.diff isOpen_interior).isClosed hKL
  have hχL : tsupport χ ⊆ L := closure_minimal (fun x hx => by_contra fun h => hx (hχ0 x h))
    hL.isClosed
  choose q hq _ hqs hqc hql using fun m => (P.localTerm m).exists_cut χ.contMDiff
    (hL.of_isClosed_subset (isClosed_tsupport _) hχL)
  let P' : Family F Λ :=
    { P with
      localTerm := q
      hasCompactDomain := hqc
      support_subset := fun m x hx => P.support_subset m ((hqs m).subset hx).1
      isSeparated := fun l x => (P.isSeparated l x).imp_right fun h => h.mono fun z hz =>
        ⟨hz.1, fun m => (hz.2 m).imp_right fun h h' => h ((hqs m).subset h').1⟩ }
  have h1 (l : Λ) (A : M → FormSpace) (x : M) : P'.term l A x =
      P.fixedTerm.toFun A x + χ x • (P.term l A x - P.fixedTerm.toFun A x) := by
    rw [Family.term, Family.term, add_sub_cancel_left, Finset.smul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun m _ => by rw [smul_comm, ← hq])
  have h2 (l : Λ) (A : M → FormSpace) (hA : ∀ x ∈ K, P.term l A x = 0) :
      P'.term l A = P.term l A := by
    refine funext fun x => (h1 l A x).trans ?_
    by_cases hx : x ∈ P.core
    · by_cases hx' : x ∈ interior K
      · rw [hA x (interior_subset hx'), hP.fixedTerm_eq, Q.eq_zero fun h =>
          hQ.ne_of_mem h (interior_subset hx') rfl, sub_zero, smul_zero, add_zero]
      · rw [(hχ1.filter_mono (nhds_le_nhdsSet (show x ∈ P.core \ interior K from
          ⟨hx, hx'⟩))).self_of_nhds, one_smul, add_sub_cancel]
    · rw [P.term_eq_of_notMem l hx, sub_self, smul_zero, add_zero]
  refine ⟨P', ⟨⟨hP.posDef, hP.isAdapted, ?_⟩, hP.fixedTerm_eq, hP.eventually_eq_one⟩,
    ⟨?_, fun m => ?_, fun hA hB hAB l => ?_⟩, fun l => ⟨rfl, h2 l⟩⟩
  · obtain ⟨R, h3, h4⟩ := hP.exists_isLocalOver
    exact ⟨R, h3, fun m => hql m _ (h4 m)⟩
  · have h3 := (hQ.mono_right interior_subset).closure_left isOpen_interior
    exact hP.fixedTerm_eq ▸ h3.mono_right hCK
  · exact disjoint_left.2 fun x hx => hLC (closure_minimal ((hqs m).subset.trans
      (inter_subset_right.trans hχL)) hL.isClosed hx)
  · obtain ⟨τ, hτ, h3⟩ := hPK l
    have h4 {A} (hA : F.IsConnection A) : P'.term l A = τ A :=
      (h2 l A fun x hx => by rw [h3 A hA, hτ.eq_zero A hx]).trans (h3 A hA)
    rw [h4 hA, h4 hB, hτ.congr hA hB fun x hx => hAB x fun h => hx (interior_subset (hCK h))]

/-- Families with terms off a neighbourhood of `C` are equal to families all of whose perturbations
are off `C`. -/
theorem Family.IsOver.exists_agreesAt {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {P : Family F Λ} (hP : P.IsOver W Q) (hPK : ∀ l, F.IsTermOff K (P.term l))
    (hQ : Disjoint Q.support K) (hC : IsClosed C) (hCK : C ⊆ interior K) :
    ∃ P' : Family F Λ, P'.IsOver W Q ∧ P'.IsOff C ∧ ∀ l, P'.AgreesAt l P l := by
  obtain ⟨P', h1, h2, h3⟩ := hP.exists_isOff (fun l => ⟨_, hPK l, fun _ _ => rfl⟩) hQ hC hCK
  exact ⟨P', h1, h2, fun l => ⟨(h3 l).1, funext fun A => (h3 l).2 A fun x => (hPK l).eq_zero A⟩⟩

variable [I.Boundaryless] {r : Equiv.Perm M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {𝒟 𝒟' : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

/-- **The images of regular families** with terms off a neighbourhood of `C`. -/
theorem Family.IsRegularIn.exists_image {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {P : Family F Λ} {k : ℤ} (hP : P.IsRegularIn W Q 𝒟 k) (hC : IsCompact C) (hCK : C ⊆ interior K)
    (hQ : Disjoint Q.support K) (h : F.IsSymmetry (fun _ : ℝ => r) (fun _ => U) C)
    (h𝒟 : ∀ z ∈ 𝒟, F.IsTermOff K z.2 ∧ h.image z ∈ 𝒟') : ∃ P' : Family F Λ,
      P'.IsRegularIn W Q 𝒟' k ∧ ∀ l, (P'.metric l, P'.term l) = h.image (P.metric l, P.term l) := by
  obtain ⟨P₁, h1, h2, h3⟩ := hP.exists_agreesAt (fun l => (h𝒟 _ (hP.mem l)).1) hQ hC.isClosed hCK
  have h' := h.comp (f := fun _ : Λ => (0 : ℝ)) contDiff_const
  have h4 (l : Λ) : ((P₁.image h2 h' hC).metric l, (P₁.image h2 h' hC).term l) =
      h.image (P.metric l, P.term l) := by
    rw [← (h3 l).1, ← (h3 l).2]
    rfl
  refine ⟨P₁.image h2 h' hC, ⟨⟨h1.image h2 h' hC, fun l => h4 l ▸ (h𝒟 _ (hP.mem l)).2⟩,
    fun x => ?_⟩, h4⟩
  have hI := Family.isImage h2 hC h' h1.posDef (c := fun _ _ => ()) (c' := fun _ _ => ())
    fun _ _ => rfl
  have hc (P : Family F Λ) (y : M) : Continuous fun l => (P.metric l).toFun y :=
    continuous_matrix fun i j => (P.isSmoothFamily_metric.contDiff y i j).continuous
  obtain ⟨R, hR⟩ := QuaternionBundle.IsSymmetry.exists_apply_map_eq (l := 0) h' hC W
  exact (hI.isRegularTo_iff (hc P₁) (hc (P₁.image h2 h' hC)) hR).2
    (Family.problem_eq h3 _ ▸ hP.isRegularTo x)

namespace QuaternionBundle.Ends.SignSystem

variable [J.Boundaryless] {k : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2}
  {o₀ : ∀ k, (N k).Signs} (σ : W.SignSystem Q k d o₀) {Λ : Type} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P P' : Family F Λ} (hP : P.IsOver W Q)
  (hP' : P'.IsOver W Q)

/-- The numbers of solutions depend only on the metrics and on the terms. -/
theorem number_eq_of_agreesAt (h : ∀ l, P.AgreesAt l P' l) (V : Set Λ)
    (x : ∀ k, (N k).CriticalClass) : σ.number hP V x = σ.number hP' V x := by
  have h1 : (σ.signs hP x).sgn (Ψ := Unit) = (σ.signs hP' x).sgn := by
    classical
    exact funext₂ fun z L => dite_congr rfl (fun hz => σ.sign_eq hP hP' (h z.1) x hz _) fun _ => rfl
  exact congrArg₂ (fun (P : Problem F.theory Λ Unit) s =>
    P.number {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} s) (Family.problem_eq h _) h1

/-- **The numbers of solutions of a family and of its image** differ by the sign of the symmetry. -/
theorem number_eq_mul [Finite κ] (hN : ∀ k, (N k).term.IsRegular) (hC : IsCompact C)
    (hCK : C ⊆ interior K) (hQ : Disjoint Q.support K) (hPK : ∀ l, F.IsTermOff K (P.term l))
    (h : F.IsSymmetry (fun _ : ℝ => r) (fun _ => U) C) {s : ℤ}
    (hs : (h.isEquivalence 0 hC).HasSign s)
    (hPP' : ∀ l, (P'.metric l, P'.term l) = h.image (P.metric l, P.term l)) (V : Set Λ)
    (x : ∀ k, (N k).CriticalClass) : σ.number hP' V x = s * σ.number hP V x := by
  obtain ⟨P₁, h1, h2, h3⟩ := hP.exists_agreesAt hPK hQ hC.isClosed hCK
  have h' := h.comp (f := fun _ : Λ => (0 : ℝ)) contDiff_const
  have h4 (l : Λ) : (P₁.image h2 h' hC).AgreesAt l P' l := by
    have h4 := hPP' l
    rw [← (h3 l).1, ← (h3 l).2] at h4
    exact ⟨(congrArg Prod.fst h4).symm, (congrArg Prod.snd h4).symm⟩
  rw [← σ.number_eq_of_agreesAt h1 hP h3, ← σ.number_eq_of_agreesAt (h1.image h2 h' hC) hP' h4]
  exact σ.number_image h1 h2 hC h' hs hN V x

end QuaternionBundle.Ends.SignSystem

end Ends

namespace Bordism

variable [I.Boundaryless] {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {W : F.Ends (slice N N') (endSign ι κ)} {Q : Perturbation F}
  {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r : ι → ℕ} {r' : κ → ℕ} {σ : SignSystem W Q o₀ r r'}
  {𝒟 𝒟' : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

/-- **The image of a path** joins the images of its ends.  Its number differs by the sign of the
symmetry. -/
theorem IsPathNumber.image [Finite ι] [Finite κ] {p p' q q' : Family F Unit} {a : Entries N N'}
    (ha : IsPathNumber σ 𝒟 p q a) (hC : IsCompact C) (hCK : C ⊆ interior K)
    (hQ : Disjoint Q.support K) {i : Equiv.Perm M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h : F.IsSymmetry (fun _ : ℝ => i) (fun _ => U) C) {s : ℤ}
    (hs : (h.isEquivalence 0 hC).HasSign s) (h𝒟 : ∀ z ∈ 𝒟, F.IsTermOff K z.2 ∧ h.image z ∈ 𝒟')
    (hp : (p'.metric (), p'.term ()) = h.image (p.metric (), p.term ()))
    (hq : (q'.metric (), q'.term ()) = h.image (q.metric (), q.term ())) :
    IsPathNumber σ 𝒟' p' q' (s • a) := by
  obtain ⟨P, hP, hPp, hPq, rfl⟩ := ha
  obtain ⟨P', hP', hPP'⟩ := hP.exists_image hC hCK hQ h h𝒟
  have h2 {p p' : Family F Unit} {m : Unit × ℝ} (hm : P.AgreesAt m p ())
      (hp : (p'.metric (), p'.term ()) = h.image (p.metric (), p.term ())) :
      P'.AgreesAt m p' () := by
    have h2 := (hPP' m).trans ((congrArg₂ (fun G τ => h.image (G, τ)) hm.1 hm.2).trans hp.symm)
    exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  refine ⟨P', hP', fun t ht => (hPp t ht).mono fun m h => h2 h hp,
    fun t ht => (hPq t ht).mono fun m h => h2 h hq, funext₂ fun x y => ?_⟩
  refine Eq.trans ?_ (congrArg Int.cast (σ.number_eq_mul hP.toIsOver hP'.toIsOver
    (fun e => (Sum.elim N N' e).isRegular) hC hCK hQ (fun l => (h𝒟 _ (hP.mem l)).1) h hs hPP' univ
      (limits x y))).symm
  simp

end Bordism

end FurtherProofs.InstantonKnot
