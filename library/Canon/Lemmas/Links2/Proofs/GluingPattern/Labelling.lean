import Canon.Lemmas.Links2.GluingPattern.Labelling
import Canon.Lemmas.Links2.Proofs.GluingPattern.Patch
import Canon.Lemmas.Topology.TetrahedralGluing.Naming

/-!
# Patches with named vertices and labelled gluing patterns

The proofs about moves of triangulations name the vertices of a patch of tetrahedra. A naming in the
sense of `TetrahedralGluing.Patch.IsNaming` is an official labelling of the gluing pattern of the
patch. The names of a port are given there by four names, of which the last one plays no part.

## Main results

* `Published2.Links.GluingPattern.isNaming_iff`: the two notions agree.
-/

open TetrahedralGluing Published2.GluingPattern

namespace Published2.Links.GluingPattern

variable {α B U : Type} {v : α → Fin 4 → U} {w : B → Fin 4 → U}

/-- The official label of a vertex of a triangle is its name; the opposite vertex has no label. -/
theorem triangleLabel_eq (x : α × Fin 4 ⊕ B) (c : Fin 4) :
    triangleLabel v (fun b i => w b (Fin.castSucc i)) x c =
      if c = portLabel x then none else some (Patch.slotName v w x c) := by
  obtain ⟨t, a⟩ | b := x
  · exact Function.update_apply _ _ _ _
  · induction c using Fin.lastCases with
    | last => exact triangleLabel_apex (.inr b)
    | cast c => exact (triangleLabel_inr b c).trans (if_neg (Fin.castSucc_lt_last c).ne).symm

variable [DecidableEq U]

/-- **Namings are labellings.** For every patch of tetrahedra the names of the vertices of its
tetrahedra and ports describe the patch, in the sense of the proofs, exactly when they are a
labelling of its gluing pattern. -/
theorem isNaming_iff (P : Patch α B) :
    P.IsNaming v w ↔ IsLabelling (patchEquiv P).1 v fun b i => w b (Fin.castSucc i) := by
  have hsome (x : α × Fin 4 ⊕ B) {c : Fin 4} (hc : c ≠ portLabel x) :
      triangleLabel v (fun b i => w b (Fin.castSucc i)) x c = some (Patch.slotName v w x c) := by
    rw [triangleLabel_eq, if_neg hc]
  have hnone (x : α × Fin 4 ⊕ B) {c : Fin 4} :
      triangleLabel v (fun b i => w b (Fin.castSucc i)) x c = none ↔ c = portLabel x := by
    rw [triangleLabel_eq]
    split_ifs with h <;> simp [h]
  constructor
  · intro h
    refine ⟨fun i j hij => h.1.eq_of_image_eq i j ?_, fun x y σ => ⟨fun hσ => ?_, ?_⟩, fun b => ?_⟩
    · simpa [← Finset.coe_inj] using hij
    · have hapex : σ (portLabel x) = portLabel y :=
        (hnone y).1 ((congrFun hσ (portLabel x)).trans ((hnone x).2 rfl))
      have hname (c : Fin 4) (hc : c ≠ portLabel x) :
          Patch.slotName v w y (σ c) = Patch.slotName v w x c := by
        have := congrFun hσ c
        rw [Function.comp_apply, hsome x hc, hsome y fun e => hc (σ.injective (e.trans hapex.symm))]
          at this
        exact Option.some_injective _ this
      by_cases hyx : y = x
      · subst hyx
        exact .inl ⟨rfl, h.1.perm_eq hapex rfl hname fun _ _ => rfl⟩
      · obtain ⟨h1, h2⟩ := h.pairing_eq hyx hapex hname
        exact .inr ⟨h1.symm, h2.symm⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · funext c
        by_cases hc : c = portLabel x
        · subst hc
          exact ((hnone _).2 (P.map_self x)).trans ((hnone x).2 rfl).symm
        · refine (hsome _ fun e => hc ((P.map x).injective (e.trans (P.map_self x).symm))).trans ?_
          rw [hsome x hc]
          exact congrArg some (h.2 x c hc)
    · exact Sum.isLeft_iff.1 (P.isLeft_port b)
  · intro h
    have hrange (x : α × Fin 4 ⊕ B) (u : U) :
        some u ∈ Set.range (triangleLabel v (fun b i => w b (Fin.castSucc i)) x) ↔
          u ∈ Patch.slotTriangle v w x := by
      simp only [Set.mem_range, triangleLabel_eq, Patch.slotTriangle, Finset.mem_image,
        Finset.mem_erase, Finset.mem_univ, and_true]
      refine exists_congr fun c => ?_
      split_ifs with hc <;> simp [hc]
    have hnr (x : α × Fin 4 ⊕ B) :
        none ∈ Set.range (triangleLabel v (fun b i => w b (Fin.castSucc i)) x) :=
      ⟨portLabel x, (hnone x).2 rfl⟩
    have hpair (x y : α × Fin 4 ⊕ B) (hne : y ≠ x)
        (ht : Patch.slotTriangle v w y = Patch.slotTriangle v w x) : y = P.partner x := by
      have hr : Set.range (triangleLabel v (fun b i => w b (Fin.castSucc i)) x) =
          Set.range (triangleLabel v (fun b i => w b (Fin.castSucc i)) y) := by
        ext (_ | u)
        · exact iff_of_true (hnr x) (hnr y)
        · rw [hrange, hrange, ht]
      let σ : Equiv.Perm (Fin 4) := (Equiv.ofInjective _ (h.triangleLabel_injective x)).trans
        ((Equiv.setCongr hr).trans (Equiv.ofInjective _ (h.triangleLabel_injective y)).symm)
      have hσ : triangleLabel v (fun b i => w b (Fin.castSucc i)) y ∘ σ =
          triangleLabel v (fun b i => w b (Fin.castSucc i)) x :=
        funext fun c => Equiv.apply_ofInjective_symm (h.triangleLabel_injective y) _
      exact (((h.triangleLabel_comp_iff x y σ).1 hσ).resolve_left fun e => hne e.1).1
    have htri (x : α × Fin 4 ⊕ B) :
        Patch.slotTriangle v w (P.partner x) = Patch.slotTriangle v w x := by
      ext u
      rw [← hrange, ← hrange, ← h.triangleLabel_partner x, Set.mem_range, Set.mem_range]
      exact (P.map x).surjective.exists
    refine ⟨⟨h.injective, fun b c hc c' hc' e => h.triangleLabel_injective (.inr b) ?_,
      fun i j e => h.range_injective ?_, fun x => ⟨P.partner x, P.partner_ne x, htri x⟩,
      fun x y z hy hz ey ez => (hpair x y hy ey).trans (hpair x z hz ez).symm, fun b b' e => ?_⟩,
      fun x c hc => ?_⟩
    · exact (hsome (.inr b) hc).trans ((congrArg some e).trans (hsome (.inr b) hc').symm)
    · simpa [← Finset.coe_inj] using e
    · by_contra hb
      have := P.isLeft_port b'
      rw [← hpair (.inr b') (.inr b) (fun e => hb (Sum.inr_injective e)) e] at this
      exact absurd this (by simp)
    · have := congrFun (h.triangleLabel_partner x) c
      rw [hsome x hc] at this
      refine Option.some_injective _ ((hsome _ fun e => hc ?_).symm.trans this)
      exact (P.map x).injective (e.trans (P.map_self x).symm)

end Published2.Links.GluingPattern
