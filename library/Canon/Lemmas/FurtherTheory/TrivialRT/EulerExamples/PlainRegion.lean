import Canon.DefectTQFT.TrivialRT.Ribbonisation
import Canon.Lemmas.DefectTQFT.Bord.Staircase
import Canon.Lemmas.DefectTQFT.Bord.SupportPoints
import Canon.Lemmas.DefectTQFT.RTDefect.SphereModel

/-!
# Bordisms in one region of weight one

## Main results

* `FurtherTheory.EulerRT.IsPlain.value_apply`: the value of such a bordism is one.
-/

universe u

open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Ribbonisation

noncomputable section

namespace FurtherTheory.EulerRT

variable (k : Type u) [Field k]

/-- The region of weight one. -/
def plainRegion : (eulerRTData k).Label 3 := ULift.up (1 : kˣ)

variable {k} {c : ℕ} {K K' : StratifiedComplex (eulerRTData k).Label c}

/-- The complex lies in the region of weight one. -/
def IsPlain (K : StratifiedComplex (eulerRTData k).Label c) : Prop :=
  ∀ s x, K.label s = some x → x = ⟨3, plainRegion k⟩

variable (k) in
/-- A sphere in this region. -/
abbrev plainSphere : DefectObj (eulerRTData k) := RTDefect.sphereObj (plainRegion k)

theorem IsPlain.of_iso (h : IsPlain K) (e : Iso K' K) : IsPlain K' := fun _ _ hx =>
  let ⟨t, ht⟩ := e.exists_label_eq hx
  h t _ ht

theorem isPlain_of_mk_eq {S : DefectObj (eulerRTData k)}
    (hS : Class.mk S.complex = .mk (plainSphere k).complex) : IsPlain S.complex := by
  obtain ⟨e⟩ := class_mk_eq_mk_iff.1 hS
  refine IsPlain.of_iso (fun s x h => ?_) e
  replace h := (RTDefect.label_tetrahedron (plainRegion k) s).symm.trans h
  split_ifs at h
  exact (Option.some.inj h).symm

theorem IsPlain.cylinder {S : DefectObj (eulerRTData k)} (h : IsPlain S.complex) :
    IsPlain (Prebordism.cylinder S).complex := fun _ x hx => h _ x (label_prism hx).2

theorem IsPlain.isEmpty_surfaceCell (h : IsPlain K) : IsEmpty (SurfaceCell K) :=
  ⟨fun t => absurd (Fin.val_eq_of_eq (congrArg Sigma.fst (h _ _ t.label_eq))) (by simp)⟩

theorem IsPlain.isEmpty_lineCell (h : IsPlain K) : IsEmpty (LineCell K) :=
  ⟨fun t => absurd (Fin.val_eq_of_eq (congrArg Sigma.fst (h _ _ t.label_eq))) (by simp)⟩

/-- The value of a bordism in the region of weight one is one. -/
theorem IsPlain.value_apply {M N : DefectObj (eulerRTData k)} {W : DefectBordism M N}
    (hW : IsPlain W.complex) {μ ν} (d : Framing W.complex W.inMap W.outMap μ ν)
    (f : EndColouring M.complex → k) (a : EndColouring M.complex) (b : EndColouring N.complex) :
    value d f b = f a := by
  have hM : IsPlain M.complex := fun s x hx =>
    hW _ x ((W.label_in s (mem_faces.2 (Option.isSome_of_eq_some hx))).trans hx)
  have hN : IsPlain N.complex := fun s x hx =>
    hW _ x ((W.label_out s (mem_faces.2 (Option.isSome_of_eq_some hx))).trans hx)
  have := hW.isEmpty_surfaceCell
  have := hW.isEmpty_lineCell
  have := hM.isEmpty_surfaceCell
  have := hM.isEmpty_lineCell
  have := hN.isEmpty_surfaceCell
  have := hN.isEmpty_lineCell
  have := finite_endColouring M.complex
  let _ := Fintype.ofFinite (EndColouring M.complex)
  let c : Colouring W.complex W.inMap W.outMap a b :=
    ⟨(fun q => isEmptyElim q.1, isEmptyElim), isEmptyElim, fun e => isEmptyElim e,
      fun e => isEmptyElim e, fun e => isEmptyElim e⟩
  refine (Finset.sum_eq_single a (fun a' _ h => absurd (Subsingleton.elim a' a) h)
    fun h => absurd (Finset.mem_univ a) h).trans ?_
  have hr (s : {p : Finset ℕ × kˣ // W.complex.label p.1 = some (regionLabel p.2)}) : s.1.2 = 1 :=
    ULift.up_injective (eq_of_heq (Sigma.mk.inj_iff.1 (hW _ _ s.2)).2)
  refine (congrArg (· * f a) (congrArg₂ (· * ·) (finprod_eq_one_of_forall_eq_one fun s => ?_)
    ((finsum_eq_single _ c fun c' h => absurd (Subsingleton.elim c' c) h).trans ?_))).trans
      ((congrArg (· * f a) (mul_one (1 : k))).trans (one_mul _))
  · exact (congrArg (fun u : kˣ => ((u ^ _ : kˣ) : k)) (hr s)).trans
      (by rw [one_zpow, Units.val_one])
  · refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (finprod_of_isEmpty _) ?_) ?_)
      (finprod_of_isEmpty _)).trans (by rw [mul_one, mul_one, mul_one])
    · exact finprod_eq_one_of_forall_eq_one fun q =>
        (hW.isEmpty_surfaceCell.false q.1.1.1).elim
    · exact finprod_eq_one_of_forall_eq_one fun q =>
        (hW.isEmpty_surfaceCell.false q.1.2.1).elim

end FurtherTheory.EulerRT
