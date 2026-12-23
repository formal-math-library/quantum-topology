/-
A fixed map is determined by its parts.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Slots
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Gluing
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Presentation

/-!
# A fixed map is determined by its parts

Two stable maps are put together along the same numbered graph, and the curves of their vertices are
isomorphic.  Then they are isomorphic, by an isomorphism that is the given one on the curves, and
the identity on the covers.  So the circle fixes such a map: a rotation of the sphere turns a cover
`z ↦ z ^ d` as a rotation of the covering sphere does.

## Main results

* `GromovWitten.FixedMaps.IsAssembly.exists_isIso`
* `GromovWitten.FixedMaps.IsAssembly.toModuli_mem_fixedLocus`
-/

open Function Set Topology Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  sigmaChartedSpace riemannSurface_sigma

noncomputable section

namespace GromovWitten.FixedMaps

/-- The rotations of the sphere fix `0` and `∞`. -/
theorem turn_endPoint (c : Circle) (s : Bool) : turn c (endPoint s) = endPoint s := by
  cases s <;> simp [endPoint]

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {N : Fin a ⊕ Fin b → ℕ} {C C' : ∀ v, StableNodalCurve (Γ.genus v) (N v)}
  {f f' : StableMap g (h + n) d} {i : ∀ v, (C v).carrier → f.curve.carrier}
  {j : Fin e → OnePoint ℂ → f.curve.carrier} {i' : ∀ v, (C' v).carrier → f'.curve.carrier}
  {j' : Fin e → OnePoint ℂ → f'.curve.carrier}

variable (Γ m C) in
/-- The disjoint union of the parts of a fixed map. -/
abbrev Parts : Type :=
  (Σ v : {v // ¬ IsPoint Γ m v}, (C v).carrier) ⊕ Σ _ : Fin e, OnePoint ℂ

namespace IsAssembly

/-- The normalisation is the disjoint union of the parts. -/
theorem exists_biholomorph (hA : IsAssembly Γ m C f i j) :
    ∃ E : RiemannSurface.Biholomorph (Parts Γ m C) f.curve.carrier,
      (∀ v x, E.toEquiv (.inl ⟨v, x⟩) = i v x) ∧ ∀ k z, E.toEquiv (.inr ⟨k, z⟩) = j k z := by
  have hb : Bijective (Sum.elim (fun p : Σ v : {v // ¬ IsPoint Γ m v}, (C v).carrier => i p.1 p.2)
      fun p : Σ _ : Fin e, OnePoint ℂ => j p.1 p.2) := by
    convert hA.bijective.comp (Equiv.sumCongr (Equiv.refl _)
      (Equiv.sigmaEquivProd (Fin e) (OnePoint ℂ))).bijective using 1
    ext (p | p) <;> rfl
  obtain ⟨E, hE⟩ := exists_biholomorph_of_bijective (mdifferentiable_sumElim
    (mdifferentiable_of_comp_sigmaMk fun v : {v // ¬ IsPoint Γ m v} => (hA.curve v v.2).1)
    (mdifferentiable_of_comp_sigmaMk fun k => (hA.cover k).1)) (.of_continuous_injective_isOpenMap
      (continuous_sumElim.2 ⟨continuous_sigma fun v => (hA.curve v v.2).2.1.continuous,
        continuous_sigma fun k => (hA.cover k).2.1.continuous⟩) hb.1
      (isOpenMap_sumElim.2 ⟨isOpenMap_sigma.2 fun v => (hA.curve v v.2).2.1.isOpenMap,
        isOpenMap_sigma.2 fun k => (hA.cover k).2.1.isOpenMap⟩)) hb
  exact ⟨E, fun v x => congrFun hE _, fun k z => congrFun hE _⟩

/-- A vertex that is a point is the end of a cover. -/
theorem exists_slotVertex_eq (hA : IsAssembly Γ m C f i j) {v : Fin a ⊕ Fin b}
    (hv : IsPoint Γ m v) : ∃ s, slotVertex Γ m (.inl s) = v := by
  obtain ⟨E, -⟩ := hA.exists_biholomorph
  obtain ⟨q⟩ := f.connected.toNonempty
  obtain ⟨x, -⟩ := E.toEquiv.surjective q.out
  rcases x with ⟨w, x⟩ | ⟨k, z⟩
  · by_contra! h
    refine w.2 ?_
    obtain ⟨p⟩ := Γ.connected.preconnected v w
    cases p with
    | nil => exact hv
    | cons hadj _ =>
      obtain ⟨-, ⟨l, rfl, -⟩ | ⟨l, -, rfl⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
      exacts [absurd rfl (h (l, false)), absurd rfl (h (l, true))]
  · exact FixedMaps.exists_slotVertex_eq k v

/-- The curves at the vertices can be replaced by isomorphic ones. -/
theorem comp (hA : IsAssembly Γ m C' f' i' j') {φ : ∀ v, (C v).carrier → (C' v).carrier}
    (hφ : ∀ v, ¬ IsPoint Γ m v → ∃ e, IsNodalIso (C v) (C' v) e ∧ ⇑e.toEquiv = φ v) :
    IsAssembly Γ m C f' (fun v => i' v ∘ φ v) j' := by
  have hmark (v) (hv : ¬ IsPoint Γ m v) (x) : φ v ((C v).mark x) = (C' v).mark x := by
    obtain ⟨e, he, h⟩ := hφ v hv
    rw [he.2, h]
  have hnode (v) (hv : ¬ IsPoint Γ m v) :
      Sym2.map (i' v ∘ φ v) '' (C v).nodePairs = Sym2.map (i' v) '' (C' v).nodePairs := by
    obtain ⟨e, he, h⟩ := hφ v hv
    rw [← he.1, ← h, Sym2.map_comp, image_comp]
  refine ⟨hA.length_slots, fun v hv => ?_, hA.cover, ?_, fun z => ?_, fun v x y hv hx => ?_,
    hA.mark_cover⟩
  · obtain ⟨e, he, h⟩ := hφ v hv
    obtain ⟨h₁, h₂, h₃⟩ := hA.curve v hv
    rw [← h]
    exact ⟨h₁.comp e.mdifferentiable_toFun, h₂.comp (biholHomeomorph e).isOpenEmbedding,
      fun x => h₃ _⟩
  · choose e he h using fun v : {v // ¬ IsPoint Γ m v} => hφ v v.2
    convert hA.bijective.comp (Equiv.sumCongr (Equiv.sigmaCongrRight fun v => (e v).toEquiv)
      (Equiv.refl _)).bijective using 1
    ext (⟨v, x⟩ | p)
    · exact congrArg (i' v) (congrFun (h v) x).symm
    · rfl
  · rw [hA.mem_nodePairs]
    refine or_congr (exists_congr fun v => and_congr_right fun hv => by rw [hnode v hv])
      (or_congr_left (exists_congr fun v => exists_congr fun x => exists_congr fun s =>
        and_congr_right fun hv => by rw [comp_apply, hmark v hv]))
  · rw [hA.mark_curve v x y hv hx, comp_apply, hmark v hv]

/-- **Maps with isomorphic parts are isomorphic**, by an isomorphism that is the given one on the
curves of the vertices and the identity on the covers. -/
theorem exists_isIso (hA : IsAssembly Γ m C f i j) (hA' : IsAssembly Γ m C' f' i' j')
    {φ : ∀ v, (C v).carrier → (C' v).carrier}
    (hφ : ∀ v, ¬ IsPoint Γ m v → ∃ e, IsNodalIso (C v) (C' v) e ∧ ⇑e.toEquiv = φ v) :
    ∃ H, f.IsIso f' H ∧ (∀ v, ¬ IsPoint Γ m v → ∀ x, H.toEquiv (i v x) = i' v (φ v x)) ∧
      ∀ k z, H.toEquiv (j k z) = j' k z := by
  replace hA' := hA'.comp hφ
  obtain ⟨E, hE, hE'⟩ := hA.exists_biholomorph
  obtain ⟨F, hF, hF'⟩ := hA'.exists_biholomorph
  set H := biholTrans (biholSymm E) F with hH
  have h₁ (v) (hv : ¬ IsPoint Γ m v) (x) : H.toEquiv (i v x) = i' v (φ v x) := by
    rw [← hE ⟨v, hv⟩ x]
    exact (congrArg F.toEquiv (E.toEquiv.symm_apply_apply _)).trans (hF ⟨v, hv⟩ x)
  have h₂ (k z) : H.toEquiv (j k z) = j' k z := by
    rw [← hE' k z]
    exact (congrArg F.toEquiv (E.toEquiv.symm_apply_apply _)).trans (hF' k z)
  have hinj : Injective (Sym2.map H.toEquiv) := Sym2.map.injective H.toEquiv.injective
  have key (w) : Sym2.map H.toEquiv w ∈ f'.curve.nodePairs ↔ w ∈ f.curve.nodePairs := by
    rw [hA.mem_nodePairs, hA'.mem_nodePairs]
    refine or_congr (exists_congr fun v => and_congr_right fun hv => ?_) (or_congr
      (exists_congr fun v => exists_congr fun x => exists_congr fun s => and_congr_right fun hv =>
        and_congr_right fun _ => ?_) (exists_congr fun s => exists_congr fun t =>
          and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_))
    · rw [show i' v ∘ φ v = H.toEquiv ∘ i v from funext fun x => (h₁ v hv x).symm, Sym2.map_comp,
        image_comp, hinj.mem_set_image]
    · rw [comp_apply, ← h₁ v hv, ← h₂, ← Sym2.map_mk, hinj.eq_iff]
    · rw [← h₂, ← h₂, ← Sym2.map_mk, hinj.eq_iff]
  refine ⟨H, ⟨?_, fun y => ?_, fun x => ?_⟩, h₁, h₂⟩
  · refine Subset.antisymm (image_subset_iff.2 fun w hw => (key w).2 hw) fun z hz => ?_
    obtain ⟨w, rfl⟩ : ∃ w, Sym2.map H.toEquiv w = z := ⟨Sym2.map H.toEquiv.symm z, by
      rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id, id]⟩
    exact ⟨w, (key w).1 hz, rfl⟩
  · by_cases hv : IsPoint Γ m (slotVertex Γ m (.inr y))
    · obtain ⟨s, hs⟩ := hA.exists_slotVertex_eq hv
      rw [hA.mark_cover y s hs.symm (hs ▸ hv), hA'.mark_cover y s hs.symm (hs ▸ hv), h₂]
    · obtain ⟨x, hx, hy⟩ := exists_getElem?_slots (Γ := Γ) (m := m) (.inr y)
      rw [hA.length_slots _ hv] at hx
      rw [hA.mark_curve _ ⟨x, hx⟩ y hv hy, hA'.mark_curve _ ⟨x, hx⟩ y hv hy, h₁ _ hv, comp_apply]
  · obtain ⟨x | ⟨k, z⟩, rfl⟩ := E.toEquiv.surjective x
    · rw [hE, h₁ _ x.1.2]
      exact ((hA'.curve _ x.1.2).2.2 _).trans ((hA.curve _ x.1.2).2.2 _).symm
    · rw [hE', h₂, (hA'.cover k).2.2, (hA.cover k).2.2]

/-- **A rotation of the sphere** turns the covers by roots of its inverse. -/
theorem smul (hA : IsAssembly Γ m C f i j) {c : Circle} {r : Fin e → Circle}
    (hr : ∀ k, r k ^ (Γ.degree k : ℕ) = c⁻¹) :
    IsAssembly Γ m C (c • f) i fun k => j k ∘ turn (r k) := by
  have hemb (k) : IsOpenEmbedding (turn (r k)) := (Homeomorph.onePointCongr
    (Homeomorph.mulLeft₀ (r k : ℂ) (r k).coe_ne_zero)).isOpenEmbedding
  refine ⟨hA.length_slots, fun v hv => ?_, fun k => ?_, ?_, fun z => ?_, hA.mark_curve,
    fun y s hy hs => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hA.curve v hv
    refine ⟨h₁, h₂, fun x => ?_⟩
    rw [StableMap.smul_toFun, h₃]
    cases v <;> simp [endPoint]
  · obtain ⟨h₁, h₂, h₃⟩ := hA.cover k
    refine ⟨h₁.comp (mdifferentiable_turn _), h₂.comp (hemb k), fun z => ?_⟩
    rw [StableMap.smul_toFun, comp_apply, h₃]
    have hc : (c : ℂ) * (r k : ℂ) ^ (Γ.degree k : ℕ) = 1 := by
      rw [← Circle.coe_pow, hr, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    induction z using OnePoint.rec with
    | infty => simp
    | coe z => simp [mul_pow, ← mul_assoc, hc]
  · refine (congrArg Bijective (funext ?_)).mp (hA.bijective.comp (Equiv.sumCongr (Equiv.refl _)
      ((Equiv.refl (Fin e)).prodShear fun k => .ofBijective _ (bijective_turn (r k)))).bijective)
    rintro (p | p) <;> rfl
  · refine (hA.mem_nodePairs z).trans ?_
    simp only [comp_apply, turn_endPoint]
    exact Iff.rfl
  · exact (hA.mark_cover y s hy hs).trans (by rw [comp_apply, turn_endPoint])

/-- A map that is turned is put together from the same parts. -/
theorem exists_smul (hA : IsAssembly Γ m C f i j) (c : Circle) :
    ∃ j'', IsAssembly Γ m C (c • f) i j'' := by
  have hroot (k) : ∃ r : Circle, r ^ (Γ.degree k : ℕ) = c⁻¹ := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((c⁻¹ : Circle) : ℂ) (Γ.degree_pos k)
    refine ⟨⟨z, mem_sphere_zero_iff_norm.2 ((pow_eq_one_iff_of_nonneg (norm_nonneg z)
      (Γ.degree_pos k).ne').1 ?_)⟩, Subtype.ext hz⟩
    rw [← norm_pow, hz, Circle.norm_coe]
  choose r hr using hroot
  exact ⟨_, hA.smul hr⟩

/-- **The circle fixes an assembled map.** -/
theorem toModuli_mem_fixedLocus (hA : IsAssembly Γ m C f i j) :
    f.toModuli ∈ fixedLocus g (h + n) d := fun c => by
  obtain ⟨j'', hA'⟩ := hA.exists_smul c
  obtain ⟨H, hH, -⟩ := hA'.exists_isIso hA (φ := fun v => id) fun v _ =>
    ⟨biholRefl _, isNodalIso_refl _, rfl⟩
  exact StableMap.toModuli_eq_iff.2 ⟨H, hH⟩

end IsAssembly

end GromovWitten.FixedMaps
