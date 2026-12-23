/-
The fibres of a stable map over other points, as further marked points of a fibre curve.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.FibreMap
import Canon.Lemmas.GromovWitten.VirtualClass.ForgetMarks
import Canon.Lemmas.GromovWitten.VirtualClass.RegularValue

/-!
# Fibres over other points

Let the stable curve `C` be the domain of a stable map, marked by the fibres over three points.
With the fibres over three other points as further marked points and without the old ones it is the
domain marked by the new fibres.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.otherFibres`: the marked points that are kept.

## Main results

* `GromovWitten.FixedMaps.StableMap.IsFibreCurve.exists_addMarks`: two fibre curves of one map.
* `GromovWitten.FixedMaps.StableMap.IsFibreCurve.exists_otherFibres`: from one to another.
-/

open Function Set StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {g n d : ℕ} {f : StableMap g n d} {q q' : Fin 3 → OnePoint ℂ}
  {C D : StableNodalCurve g (n + 3 * d)}

variable (n d) in
/-- The first `n` and the last `3 d` of `n + 3 d + 3 d` marked points. -/
def otherFibres : Fin (n + 3 * d) → Fin (n + 3 * d + 3 * d) :=
  Fin.append (fun i => Fin.castAdd (3 * d) (Fin.castAdd (3 * d) i)) (Fin.natAdd (n + 3 * d))

/-- They are different. -/
theorem injective_otherFibres : Injective (otherFibres n d) :=
  Fin.append_injective_iff.2 ⟨fun _ _ h => Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ h),
    Fin.natAdd_injective _ _, fun i j h => by
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega⟩

/-- An isomorphism of the nodes carries branches to branches. -/
theorem mem_branchSet_iff_of_nodePairs {m k : ℕ} {N : NodalCurve m} {C : StableNodalCurve g k}
    {e : C.carrier ≃ N.carrier} (he : Sym2.map e '' C.nodePairs = N.nodePairs) {y : C.carrier} :
    e y ∈ N.branchSet ↔ y ∈ C.branchSet := by
  have h (z) : z ∈ N.branchSet ↔ ∃ p ∈ N.nodePairs, z ∈ p := by
    simp only [NodalCurve.branchSet, NodalCurve.branch, NodalCurve.nodePairs, mem_range,
      Prod.exists, Bool.exists_bool, exists_exists_eq_and, Sym2.mem_iff, eq_comm (a := z),
      Bool.false_eq_true, if_false, if_true]
  rw [h, ← he, exists_mem_image, mem_branchSet_iff]
  simp only [Sym2.mem_map, e.injective.eq_iff, exists_eq_right]

/-- The domain of a stable map with other fibres as marked points. -/
theorem keepsMarks_otherFibres {e : RiemannSurface.Biholomorph C.carrier f.curve.carrier}
    {e' : RiemannSurface.Biholomorph D.carrier f.curve.carrier}
    (he : Sym2.map e.toEquiv '' C.nodePairs = f.curve.nodePairs)
    (hm : ∀ i, e.toEquiv (C.mark (Fin.castAdd (3 * d) i)) = f.curve.mark i)
    (he' : Sym2.map e'.toEquiv '' D.nodePairs = f.curve.nodePairs)
    (hm' : ∀ i, e'.toEquiv (D.mark (Fin.castAdd (3 * d) i)) = f.curve.mark i)
    {x : Fin (3 * d) → C.carrier} (hx hs)
    (hex : ∀ k, e.toEquiv (x k) = e'.toEquiv (D.mark (Fin.natAdd n k))) :
    KeepsMarks (C.addMarks x hx hs) (otherFibres n d) D := by
  have h (y) : (biholTrans e' (biholSymm e)).toEquiv y = e.toEquiv.symm (e'.toEquiv y) := rfl
  refine ⟨biholTrans e' (biholSymm e), ?_, fun i => ?_⟩
  · refine (image_congr fun p _ =>
      (Sym2.map_map (g := e.toEquiv.symm) (f := e'.toEquiv) p).symm).trans ?_
    rw [← image_image, he', ← he, image_image]
    refine (image_congr fun p _ => ?_).trans (image_id _)
    simp [Sym2.map_map]
  · rw [h, Equiv.symm_apply_eq]
    induction i using Fin.addCases with
    | left i =>
      rw [otherFibres, Fin.append_left, StableNodalCurve.mark_addMarks_castAdd, hm, hm']
    | right k =>
      rw [otherFibres, Fin.append_right, StableNodalCurve.mark_addMarks_natAdd, hex]

/-- **Two fibre curves of one stable map** over triples without common points: on the first one the
fibres over the second triple are further marked points. -/
theorem IsFibreCurve.exists_addMarks (h : IsFibreCurve f q C) (h' : IsFibreCurve f q' D)
    (hd : Disjoint (range q) (range q')) :
    ∃ φ x hx hs, IsFibreMap C q φ ∧
      (∀ i, φ ⁻¹' {q' i} = range fun j => x (finProdFinEquiv (i, j))) ∧
        KeepsMarks (C.addMarks x hx hs) (otherFibres n d) D := by
  obtain ⟨e, he1, he2, hφ⟩ := h.exists_isFibreMap
  have hreg := h'.isRegularValue
  obtain ⟨e', he'1, he'2, he'3⟩ := h'
  let x : Fin (3 * d) → C.carrier := fun k => e.toEquiv.symm (e'.toEquiv (D.mark (Fin.natAdd n k)))
  have hex : ∀ k, e.toEquiv (x k) = e'.toEquiv (D.mark (Fin.natAdd n k)) := fun k =>
    e.toEquiv.apply_symm_apply _
  have hfx : ∀ i, f.toFun ∘ e.toEquiv ⁻¹' {q' i} = range fun j => x (finProdFinEquiv (i, j)) :=
    fun i => by
      rw [preimage_comp, he'3, ← Equiv.image_symm_eq_preimage, ← range_comp]
      rfl
  have hx : Injective x := fun k k' h =>
    Fin.natAdd_injective _ _ (D.injective_mark (e'.toEquiv.injective (e.toEquiv.symm.injective h)))
  have hxs : ∀ k, x k ∉ C.branchSet ∪ range C.mark := by
    intro k
    obtain ⟨⟨i', j⟩, rfl⟩ := finProdFinEquiv.surjective k
    have hk : f.toFun (e.toEquiv (x (finProdFinEquiv (i', j)))) = q' i' :=
      (hfx i').superset ⟨j, rfl⟩
    rintro (h | ⟨i, hi⟩)
    · exact disjoint_left.1 (hreg _).2 hk (Or.inl ((mem_branchSet_iff_of_nodePairs he1).2 h))
    · induction i using Fin.addCases with
      | left i => exact disjoint_left.1 (hreg _).2 hk (Or.inr ⟨i, by rw [← he2, hi]⟩)
      | right m =>
        obtain ⟨⟨i, j'⟩, rfl⟩ := finProdFinEquiv.surjective m
        refine disjoint_left.1 hd ⟨i, rfl⟩ ⟨i', ?_⟩
        rw [← hk, ← hi]
        exact (hφ.preimage_eq i).superset ⟨j', rfl⟩
  exact ⟨_, x, hx, hxs, hφ, hfx, keepsMarks_otherFibres he1 he2 he'1 he'2 hx hxs hex⟩

/-- **From one fibre curve to another.**  If on a fibre curve of a stable map the fibres over three
other points are no special points, they make it a fibre curve over these points. -/
theorem IsFibreCurve.exists_otherFibres (h : IsFibreCurve f q C) :
    ∃ φ, IsFibreMap C q φ ∧ ∀ (p : Fin 3 → OnePoint ℂ) (x : Fin (3 * d) → C.carrier) hx hs,
      Injective p → (∀ i, φ ⁻¹' {p i} = range fun j => x (finProdFinEquiv (i, j))) →
        ∃ D, IsFibreCurve f p D ∧ KeepsMarks (C.addMarks x hx hs) (otherFibres n d) D := by
  obtain ⟨e, he1, he2, hφ⟩ := h.exists_isFibreMap
  refine ⟨_, hφ, fun p x hx hs hp hφx => ?_⟩
  have hpx : ∀ i, f.toFun ⁻¹' {p i} = range fun j => e.toEquiv (x (finProdFinEquiv (i, j))) :=
    fun i => by
      rw [range_comp' e.toEquiv, ← hφx, preimage_comp, Equiv.image_preimage]
  have hxs : ∀ k, e.toEquiv (x k) ∉ f.curve.specialSet := by
    rintro k (h | ⟨i, hi⟩)
    · exact hs k (Or.inl ((mem_branchSet_iff_of_nodePairs he1).1 h))
    · exact hs k (Or.inr ⟨_, e.toEquiv.injective ((he2 i).trans hi)⟩)
  obtain ⟨D, e', h1, h2, h3⟩ := f.exists_fibreCurve hp
    (x := fun p => e.toEquiv (x (finProdFinEquiv p)))
    (e.toEquiv.injective.comp (hx.comp finProdFinEquiv.injective)) (fun _ => hxs _) hpx
  refine ⟨D, ⟨e', h1, h2, fun i => ?_⟩, keepsMarks_otherFibres he1 he2 h1 h2 hx hs fun k => ?_⟩
  · simp only [hpx, h3]
  · obtain ⟨k, rfl⟩ := finProdFinEquiv.surjective k
    exact (h3 k).symm

end GromovWitten.FixedMaps.StableMap
