/-
Lemmas only: without windows all vertices are joined over the integers.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.JoinedWindows
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SphereStep
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Windows

/-!
# Vertices without windows

Moves over the integers join any two vertices of a based manifold when no windows are given.
-/

open Set FloerAnalysis HeegaardFloer OrderDual StatementNotions
open scoped Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

section Univ

variable {R : Type*} [CommRing R] {G G' ι : Type*} {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R}

theorem HasClass.add {v w : G × Flavour.hat.levels →₀ R} {h k : levelHomology c Flavour.hat.levels}
    (hv : HasClass v h) (hw : HasClass w k) : HasClass (v + w) (h + k) := by
  obtain ⟨hv, rfl⟩ := hv
  obtain ⟨hw, rfl⟩ := hw
  exact ⟨map_add (Module.AEval'.of (lowerLevel R G Flavour.hat.levels)) v w ▸ add_mem hv hw,
    (congrArg Submodule.Quotient.mk (Subtype.ext (map_add _ v w))).trans
      (Submodule.Quotient.mk_add _)⟩

theorem HasClass.smul {v : G × Flavour.hat.levels →₀ R} {h : levelHomology c Flavour.hat.levels}
    (r : R) (hv : HasClass v h) : HasClass (r • v) (Polynomial.C r • h) := by
  obtain ⟨hv, rfl⟩ := hv
  have h1 : Module.AEval'.of (lowerLevel R G Flavour.hat.levels) (r • v) =
      Polynomial.C r • Module.AEval'.of (lowerLevel R G Flavour.hat.levels) v := by
    simp
  exact ⟨h1 ▸ Submodule.smul_mem _ _ hv, congrArg Submodule.Quotient.mk (Subtype.ext h1 :
    (⟨_, h1 ▸ Submodule.smul_mem _ _ hv⟩ : stableCycles _ _) = Polynomial.C r • ⟨_, hv⟩)⟩

theorem hasClass_zero : HasClass (0 : G × Flavour.hat.levels →₀ R)
    (0 : levelHomology c Flavour.hat.levels) := by
  obtain ⟨h, h0⟩ := exists_hasClass (c := c) (map_zero _)
  simpa using h0.smul 0

/-- Every class is that of a cycle. -/
theorem exists_hasClass_of (h : levelHomology c Flavour.hat.levels) :
    ∃ v : G × Flavour.hat.levels →₀ R, HasClass v h := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  obtain ⟨v, rfl⟩ := (Module.AEval'.of (lowerLevel R G Flavour.hat.levels)).surjective u
  exact ⟨v, hu, rfl⟩

/-- A cycle is a boundary exactly when its class vanishes. -/
theorem HasClass.mem_boundariesOn_univ {v : G × Flavour.hat.levels →₀ R}
    {h : levelHomology c Flavour.hat.levels} (hv : HasClass v h) :
    v ∈ boundariesOn c univ ↔ h = 0 := by
  have h1 := hasClass_zero.iff_of_cycle hv.cycle
  rw [sub_zero] at h1
  refine ⟨fun h2 => hv.unique (h1.2 (LinearMap.map_le_range h2)), ?_⟩
  rintro rfl
  obtain ⟨b, rfl⟩ := h1.1 hv
  exact ⟨b, fun _ _ => mem_univ _, rfl⟩

/-- **All isomorphisms restrict to the whole complexes.** -/
theorem restrictsTo_univ [Preorder ι]
    (F : levelHomology c Flavour.hat.levels ≃ₗ[R[X]] levelHomology c' Flavour.hat.levels) :
    RestrictsTo (fun _ : ι => univ) (fun _ => univ) F := by
  refine ⟨fun _ =>
    { carrier := {p | ∃ h, HasClass p.1 h ∧ HasClass p.2 (F h)}
      add_mem' := fun ⟨h, h1, h2⟩ ⟨k, h3, h4⟩ => ⟨h + k, h1.add h3, map_add F h k ▸ h2.add h4⟩
      zero_mem' := ⟨0, hasClass_zero, map_zero F ▸ hasClass_zero⟩
      smul_mem' := fun r p ⟨h, h1, h2⟩ => ⟨Polynomial.C r • h, h1.smul r, by
        rw [map_smul]
        exact h2.smul r⟩ },
    fun _ _ _ => le_rfl, fun _ => ⟨fun v hv => ?_, fun w hw => ?_, fun v w ⟨h, h1, h2⟩ => ?_⟩⟩
  · obtain ⟨h, hv⟩ := exists_hasClass hv.2
    exact (exists_hasClass_of (F h)).imp fun w hw => ⟨h, hv, hw⟩
  · obtain ⟨h, hw⟩ := exists_hasClass hw.2
    exact (exists_hasClass_of (F.symm h)).imp fun v hv => ⟨_, hv, by rwa [F.apply_symm_apply]⟩
  · exact ⟨⟨fun _ _ => mem_univ _, h1.cycle⟩, ⟨fun _ _ => mem_univ _, h2.cycle⟩,
      h1.mem_boundariesOn_univ.trans (F.map_eq_zero_iff.symm.trans h2.mem_boundariesOn_univ.symm),
      fun k => ⟨fun h3 => h1.unique h3 ▸ h2, fun h3 => F.injective (h2.unique h3) ▸ h1⟩⟩

end Univ

variable {X : BasedThreeManifold} {s : X.SpinClass} {κ : Type*} [IsEmpty κ]

theorem windows_of_isEmpty (W : κ → Set X.carrier) (n : FloerVertex X Flavour.hat s) :
    windows W n = fun _ => univ :=
  funext fun _ => eq_univ_of_forall fun _ j => isEmptyElim (j : κ)

/-- **Vertices of genus zero** are joined to some of positive genus. -/
theorem exists_joinsWindows_of_isEmpty (W : κ → Set X.carrier) (n : FloerVertex X Flavour.hat s) :
    ∃ n', 0 < n'.diagram.genus ∧ JoinsWindows (windows W n) (windows W n') := by
  rcases Nat.eq_zero_or_pos n.diagram.genus with hn | hn
  · obtain ⟨n', h0, hstep⟩ := exists_isSignedStepMap_of_genus_eq_zero n hn
    refine ⟨n', h0, ?_⟩
    rw [windows_of_isEmpty, windows_of_isEmpty]
    refine ⟨fun o => ?_, fun o' => ?_⟩
    · obtain ⟨o'⟩ := n'.diagram.nonempty_orientations
      obtain ⟨e, he⟩ := hstep o o'
      exact ⟨o', e, .single he, restrictsTo_univ e⟩
    · obtain ⟨o⟩ := n.diagram.nonempty_orientations
      obtain ⟨e, he⟩ := hstep o o'
      exact ⟨o, e.symm, .single (.symm e he), restrictsTo_univ e.symm⟩
  · exact ⟨n, hn, .refl (monotone_windows W n)⟩

end FurtherProofs.ContactClass
