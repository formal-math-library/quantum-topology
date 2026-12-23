/-
Maps between the homologies of two endomorphisms.
-/
import Canon.InstantonFloer.Admissible.Complex

/-!
# Maps on the homology of an endomorphism

The homology of an endomorphism `D` of a complex vector space is `CyclesModBoundaries D`, its
kernel modulo the part of its image in the kernel.  A linear map that intertwines two endomorphisms
induces a map of their homologies, homotopic maps induce the same one, and maps that are inverse up
to homotopy induce inverse maps.

## Main definitions

* `FurtherProofs.AdmissibleFloer.homologyMap f hf`: the map that the chain map `f` induces.
* `FurtherProofs.AdmissibleFloer.Homotopic D E f g`: the maps `f` and `g` differ by `E h + h D`.

## Main results

* `FurtherProofs.AdmissibleFloer.homologyMap_eq_of_homotopic`: homotopic maps induce the same map.
* `FurtherProofs.AdmissibleFloer.exists_equiv_of_homotopic`: homotopy equivalences induce
  equivalences.
* `FurtherProofs.AdmissibleFloer.inducedEndomorphism_eq`: the operator of an endomorphism that
  commutes with the differential.
* `FurtherProofs.AdmissibleFloer.homologyMap_comp_inducedEndomorphism`: chain maps which intertwine
  operators up to homotopy intertwine them on homology.
-/

noncomputable section

open InstantonFloer.Admissible

namespace FurtherProofs.AdmissibleFloer

variable {V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] {D : V →ₗ[ℂ] V} {E : W →ₗ[ℂ] W} {F : U →ₗ[ℂ] U}

theorem mem_ker_of_comp_eq {f : V →ₗ[ℂ] W} (hf : E ∘ₗ f = f ∘ₗ D) (x : V)
    (hx : x ∈ LinearMap.ker D) : f x ∈ LinearMap.ker E := by
  have h := LinearMap.congr_fun hf x
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero] at h

/-- The map of homologies that a chain map induces. -/
def homologyMap (f : V →ₗ[ℂ] W) (hf : E ∘ₗ f = f ∘ₗ D) :
    CyclesModBoundaries D →ₗ[ℂ] CyclesModBoundaries E :=
  Submodule.mapQ _ _ (f.restrict (mem_ker_of_comp_eq hf)) <| by
    rintro ⟨x, hx⟩ ⟨y, rfl⟩
    exact ⟨f y, LinearMap.congr_fun hf y⟩

@[simp]
theorem homologyMap_mk (f : V →ₗ[ℂ] W) (hf : E ∘ₗ f = f ∘ₗ D) (x : LinearMap.ker D) :
    homologyMap f hf ((boundariesIn D).mkQ x) =
      (boundariesIn E).mkQ ⟨f x, mem_ker_of_comp_eq hf x x.2⟩ := rfl

theorem homologyMap_id (h : D ∘ₗ LinearMap.id = LinearMap.id ∘ₗ D) :
    homologyMap LinearMap.id h = LinearMap.id := by
  ext x
  rfl

theorem homologyMap_comp {g : W →ₗ[ℂ] U} {f : V →ₗ[ℂ] W} (hg : F ∘ₗ g = g ∘ₗ E)
    (hf : E ∘ₗ f = f ∘ₗ D) (h : F ∘ₗ g ∘ₗ f = (g ∘ₗ f) ∘ₗ D) :
    homologyMap (g ∘ₗ f) h = homologyMap g hg ∘ₗ homologyMap f hf := by
  ext x
  rfl

theorem comp_eq_comp {g : W →ₗ[ℂ] U} {f : V →ₗ[ℂ] W} (hg : F ∘ₗ g = g ∘ₗ E)
    (hf : E ∘ₗ f = f ∘ₗ D) : F ∘ₗ g ∘ₗ f = (g ∘ₗ f) ∘ₗ D := by
  rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hf, LinearMap.comp_assoc]

variable (D E) in
/-- The maps `f` and `g` are homotopic: they differ by `E h + h D` for a linear map `h`. -/
def Homotopic (f g : V →ₗ[ℂ] W) : Prop := ∃ h : V →ₗ[ℂ] W, f - g = E ∘ₗ h + h ∘ₗ D

theorem Homotopic.refl (f : V →ₗ[ℂ] W) : Homotopic D E f f := ⟨0, by simp⟩

theorem Homotopic.symm {f g : V →ₗ[ℂ] W} (h : Homotopic D E f g) : Homotopic D E g f := by
  obtain ⟨h, e⟩ := h
  exact ⟨-h, by rw [← neg_sub, e, LinearMap.comp_neg, LinearMap.neg_comp, neg_add]⟩

theorem Homotopic.trans {f g k : V →ₗ[ℂ] W} (h : Homotopic D E f g) (h' : Homotopic D E g k) :
    Homotopic D E f k := by
  obtain ⟨h, e⟩ := h
  obtain ⟨h', e'⟩ := h'
  refine ⟨h + h', ?_⟩
  rw [← sub_add_sub_cancel f g k, e, e', LinearMap.comp_add, LinearMap.add_comp]
  abel

theorem Homotopic.add {f g f' g' : V →ₗ[ℂ] W} (h : Homotopic D E f g)
    (h' : Homotopic D E f' g') : Homotopic D E (f + f') (g + g') := by
  obtain ⟨h, e⟩ := h
  obtain ⟨h', e'⟩ := h'
  refine ⟨h + h', ?_⟩
  rw [add_sub_add_comm, e, e', LinearMap.comp_add, LinearMap.add_comp]
  abel

theorem Homotopic.smul {f g : V →ₗ[ℂ] W} (c : ℂ) (h : Homotopic D E f g) :
    Homotopic D E (c • f) (c • g) := by
  obtain ⟨h, e⟩ := h
  exact ⟨c • h, by rw [← smul_sub, e, smul_add, LinearMap.comp_smul, LinearMap.smul_comp]⟩

theorem Homotopic.comp_left {f g : V →ₗ[ℂ] W} (h : Homotopic D E f g) {k : W →ₗ[ℂ] U}
    (hk : F ∘ₗ k = k ∘ₗ E) : Homotopic D F (k ∘ₗ f) (k ∘ₗ g) := by
  obtain ⟨h, e⟩ := h
  refine ⟨k ∘ₗ h, ?_⟩
  rw [← LinearMap.comp_sub, e, LinearMap.comp_add, ← LinearMap.comp_assoc, ← hk,
    LinearMap.comp_assoc, LinearMap.comp_assoc]

theorem Homotopic.comp_right {f g : W →ₗ[ℂ] U} (h : Homotopic E F f g) {k : V →ₗ[ℂ] W}
    (hk : E ∘ₗ k = k ∘ₗ D) : Homotopic D F (f ∘ₗ k) (g ∘ₗ k) := by
  obtain ⟨h, e⟩ := h
  refine ⟨h ∘ₗ k, ?_⟩
  rw [← LinearMap.sub_comp, e, LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc,
    LinearMap.comp_assoc, hk]

/-- **Homotopic chain maps induce the same map of homologies.** -/
theorem homologyMap_eq_of_homotopic {f g : V →ₗ[ℂ] W} (hf : E ∘ₗ f = f ∘ₗ D)
    (hg : E ∘ₗ g = g ∘ₗ D) (h : Homotopic D E f g) : homologyMap f hf = homologyMap g hg := by
  obtain ⟨h, e⟩ := h
  refine LinearMap.ext fun c => ?_
  obtain ⟨x, rfl⟩ := (boundariesIn D).mkQ_surjective c
  rw [homologyMap_mk, homologyMap_mk, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq]
  refine ⟨h x, ?_⟩
  have h1 := LinearMap.congr_fun e (x : V)
  rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.mem_ker.1 x.2, map_zero, add_zero] at h1
  exact h1.symm

/-- **Homotopy equivalences induce equivalences of homologies.** -/
theorem exists_equiv_of_homotopic {f : V →ₗ[ℂ] W} {g : W →ₗ[ℂ] V} (hf : E ∘ₗ f = f ∘ₗ D)
    (hg : D ∘ₗ g = g ∘ₗ E) (h : Homotopic D D (g ∘ₗ f) LinearMap.id)
    (h' : Homotopic E E (f ∘ₗ g) LinearMap.id) :
    ∃ e : CyclesModBoundaries D ≃ₗ[ℂ] CyclesModBoundaries E,
      (e : CyclesModBoundaries D →ₗ[ℂ] CyclesModBoundaries E) = homologyMap f hf := by
  refine ⟨LinearEquiv.ofLinearMap (homologyMap f hf) (homologyMap g hg) ?_ ?_, rfl⟩
  · rw [← homologyMap_comp hf hg (comp_eq_comp hf hg),
      homologyMap_eq_of_homotopic _ (by simp) h', homologyMap_id]
  · rw [← homologyMap_comp hg hf (comp_eq_comp hg hf),
      homologyMap_eq_of_homotopic _ (by simp) h, homologyMap_id]

/-- **The operator that an endomorphism of the chains induces** when it commutes with the
differential. -/
theorem inducedEndomorphism_eq {T : V →ₗ[ℂ] V} (hT : D ∘ₗ T = T ∘ₗ D) :
    inducedEndomorphism D T = homologyMap T hT := by
  have h : ∃ hT : ∀ z ∈ LinearMap.ker D, T z ∈ LinearMap.ker D,
      boundariesIn D ≤ (boundariesIn D).comap (T.restrict hT) := by
    refine ⟨mem_ker_of_comp_eq hT, ?_⟩
    rintro ⟨x, hx⟩ ⟨y, rfl⟩
    exact ⟨T y, LinearMap.congr_fun hT y⟩
  rw [inducedEndomorphism, dif_pos h]
  rfl

/-- **Chain maps that intertwine operators up to homotopy** intertwine the induced operators. -/
theorem homologyMap_comp_inducedEndomorphism {f : V →ₗ[ℂ] W} (hf : E ∘ₗ f = f ∘ₗ D)
    {T : V →ₗ[ℂ] V} {S : W →ₗ[ℂ] W} (hT : D ∘ₗ T = T ∘ₗ D) (hS : E ∘ₗ S = S ∘ₗ E)
    (h : Homotopic D E (f ∘ₗ T) (S ∘ₗ f)) :
    homologyMap f hf ∘ₗ inducedEndomorphism D T =
      inducedEndomorphism E S ∘ₗ homologyMap f hf := by
  rw [inducedEndomorphism_eq hT, inducedEndomorphism_eq hS,
    ← homologyMap_comp hf hT (comp_eq_comp hf hT), ← homologyMap_comp hS hf (comp_eq_comp hS hf)]
  exact homologyMap_eq_of_homotopic _ _ h

/-- Operators which commute up to homotopy commute on homology. -/
theorem commute_inducedEndomorphism {T S : V →ₗ[ℂ] V} (hT : D ∘ₗ T = T ∘ₗ D)
    (hS : D ∘ₗ S = S ∘ₗ D) (h : Homotopic D D (T ∘ₗ S) (S ∘ₗ T)) :
    Commute (inducedEndomorphism D T) (inducedEndomorphism D S) := by
  rw [inducedEndomorphism_eq hT]
  exact homologyMap_comp_inducedEndomorphism hT hS hS h

end FurtherProofs.AdmissibleFloer
