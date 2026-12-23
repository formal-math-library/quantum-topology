/-
The fibres of assembled stable maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblyNodes
import Canon.Lemmas.GromovWitten.VirtualClass.Obstruction
import Canon.Lemmas.GromovWitten.VirtualClass.PartGluing
import Canon.Lemmas.GromovWitten.VirtualClass.RegularValue

/-!
# The fibres of assembled maps

Stable maps that are put together along one graph differ only in the curves at their vertices, on
which they are constant.  So over a point with a finite fibre they have the same points, and these
lie on the covers.  If the domain of one such map is a stable curve with three fibres as further
marked points, then so is that of each, and these curves are glued in the same way from the curves
at the vertices and from fixed spheres.

## Main results

* `GromovWitten.FixedMaps.IsAssembly.exists_fibrePlace`
* `GromovWitten.FixedMaps.IsAssembly.exists_isPartGluing`
-/

open Function Set Topology Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli RiemannSurface
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps.IsAssembly

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {N : Fin a ⊕ Fin b → ℕ} {C C' : ∀ v, StableNodalCurve (Γ.genus v) (N v)}
  {f f' : StableMap g (h + n) d} {i : ∀ v, (C v).carrier → f.curve.carrier}
  {j : Fin e → OnePoint ℂ → f.curve.carrier} {i' : ∀ v, (C' v).carrier → f'.curve.carrier}
  {j' : Fin e → OnePoint ℂ → f'.curve.carrier}

/-- No curve of a vertex lies over a point with a finite fibre. -/
theorem endPoint_ne_of_finite (hA : IsAssembly Γ m C f i j) {q : OnePoint ℂ}
    (hq : (f.toFun ⁻¹' {q}).Finite) {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v) :
    endPoint v.isRight ≠ q := by
  rintro rfl
  obtain ⟨x⟩ := nonempty_carrier (C v)
  exact infinite_of_isOpen_mem (hA.curve v hv).2.1.isOpen_range (mem_range_self x)
    (hq.subset (range_subset_iff.2 (hA.curve v hv).2.2))

/-- The points over a point with a finite fibre lie on the covers. -/
theorem exists_cover_eq (hA : IsAssembly Γ m C f i j) {q : OnePoint ℂ}
    (hq : (f.toFun ⁻¹' {q}).Finite) {x : f.curve.carrier} (hx : f.toFun x = q) :
    ∃ p : Fin e × OnePoint ℂ, j p.1 p.2 = x := by
  obtain ⟨⟨v, y⟩ | p, rfl⟩ := hA.bijective.2 x
  · exact (hA.endPoint_ne_of_finite hq v.2 (((hA.curve v v.2).2.2 y).symm.trans hx)).elim
  · exact ⟨p, rfl⟩

/-- Which points of the covers are nodes or marked points depends on the graph only. -/
theorem cover_mem_specialSet (hA : IsAssembly Γ m C f i j) (hA' : IsAssembly Γ m C' f' i' j')
    {k : Fin e} {z : OnePoint ℂ} (hz : j' k z ∈ f'.curve.specialSet) :
    j k z ∈ f.curve.specialSet := by
  obtain hz | ⟨y, hy⟩ := hz
  · rw [f'.curve.mem_branchSet_iff_exists_pair, ← mem_branches_iff] at hz
    obtain ⟨s, rfl⟩ := hA'.exists_eq_endPoint hz
    exact .inl (f.curve.mem_branchSet_iff_exists_pair.2 (mem_branches_iff.1
      ((hA.mem_branches_cover (s := (k, s))).2 (hA'.mem_branches_cover.1 hz))))
  · by_cases hv : IsPoint Γ m (slotVertex Γ m (.inr y))
    · obtain ⟨s, hs⟩ := hA.exists_slotVertex_eq hv
      obtain ⟨rfl, rfl⟩ :=
        hA'.cover_injective (hy.symm.trans (hA'.mark_cover y s hs.symm (hs ▸ hv)))
      exact .inr ⟨y, hA.mark_cover y s hs.symm (hs ▸ hv)⟩
    · obtain ⟨x, hx, hxy⟩ := exists_getElem?_slots (Γ := Γ) (m := m) (.inr y)
      rw [hA'.length_slots _ hv] at hx
      exact (hA'.curve_ne_cover hv _ k z ((hA'.mark_curve _ ⟨x, hx⟩ y hv hxy).symm.trans hy)).elim

/-- **The fibres of assembled maps.**  Let a stable curve be the domain of an assembled map, marked
by the fibres over three points.  The points of these fibres are points `p l` of the covers.  Then
the domain of every map that is assembled along the same graph, marked at the same points `p l` of
the covers, is a stable curve too, and these are the fibres of that map. -/
theorem exists_fibrePlace (hA : IsAssembly Γ m C f i j) {q : Fin 3 → OnePoint ℂ} (hq : Injective q)
    {D : StableNodalCurve g (h + n + 3 * d)} {E : Biholomorph D.carrier f.curve.carrier}
    (hE : f.IsFibreIso D q E) : ∃ p : Fin (3 * d) → Fin e × OnePoint ℂ,
      (∀ l, E.toEquiv (D.mark (Fin.natAdd (h + n) l)) = j (p l).1 (p l).2) ∧
      ∀ {C : ∀ v, StableNodalCurve (Γ.genus v) (N v)} {f : StableMap g (h + n) d}
        {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier},
        IsAssembly Γ m C f i j → ∃ (D' : StableNodalCurve g (h + n + 3 * d))
          (E' : Biholomorph D'.carrier f.curve.carrier), f.IsFibreIso D' q E' ∧
            ∀ l, E'.toEquiv (D'.mark (Fin.natAdd (h + n) l)) = j (p l).1 (p l).2 := by
  obtain ⟨hE, hm, hf⟩ := hE
  have hfin (i) : (f.toFun ⁻¹' {q i}).Finite := hf i ▸ finite_range _
  have hl (l : Fin 3 × Fin d) :
      f.toFun (E.toEquiv (D.mark (Fin.natAdd (h + n) (finProdFinEquiv l)))) = q l.1 :=
    (hf l.1).symm.subset ⟨l.2, rfl⟩
  choose p hp using fun l => hA.exists_cover_eq (hfin l.1) (hl l)
  have hp₁ (l : Fin (3 * d)) : j (p (finProdFinEquiv.symm l)).1 (p (finProdFinEquiv.symm l)).2 =
      E.toEquiv (D.mark (Fin.natAdd (h + n) l)) := by
    rw [hp, Equiv.apply_symm_apply]
  refine ⟨fun l => p (finProdFinEquiv.symm l), fun l => (hp₁ l).symm, fun {C' f' i' j'} hA' => ?_⟩
  have hf' (i) : f'.toFun ⁻¹' {q i} = range fun t => j' (p (i, t)).1 (p (i, t)).2 := by
    refine Subset.antisymm (fun x hx => ?_) (range_subset_iff.2 fun t => ?_)
    · obtain ⟨⟨v, y⟩ | ⟨k, z⟩, rfl⟩ := hA'.bijective.2 x
      · exact (hA.endPoint_ne_of_finite (hfin i) v.2
          (((hA'.curve v v.2).2.2 y).symm.trans hx)).elim
      · obtain ⟨t, ht⟩ := (hf i).subset (show f.toFun (j k z) = q i by
          rw [(hA.cover k).2.2, ← (hA'.cover k).2.2]; exact hx)
        obtain ⟨h1, h2⟩ := hA.cover_injective ((hp (i, t)).trans ht)
        exact ⟨t, by simp only [h1, h2]; rfl⟩
    · rw [mem_preimage, mem_singleton_iff, (hA'.cover _).2.2, ← (hA.cover _).2.2, hp, hl]
  have hinj : Injective fun l => j' (p l).1 (p l).2 := fun l l' h => by
    obtain ⟨h1, h2⟩ := hA'.cover_injective h
    exact finProdFinEquiv.injective (Fin.natAdd_injective _ _ (D.injective_mark
      (E.toEquiv.injective ((hp l).symm.trans ((congrArg₂ j h1 h2).trans (hp l'))))))
  have hs (l) : j' (p l).1 (p l).2 ∉ f'.curve.specialSet := fun h => by
    obtain h | ⟨y, hy⟩ := hp l ▸ hA.cover_mem_specialSet hA' h
    · rw [f.curve.mem_branchSet_iff_exists_pair, ← hE] at h
      obtain ⟨_, ⟨w, hw, rfl⟩, hx⟩ := h
      obtain ⟨x, hx, hxl⟩ := Sym2.mem_map.1 hx
      obtain ⟨b, hb⟩ := (toNodalCurve D).mem_branchSet_iff_exists_pair.2 ⟨w, hw, hx⟩
      exact D.mark_ne_branch _ b ((E.toEquiv.injective hxl).symm.trans hb.symm)
    · have h := congrArg Fin.val (D.injective_mark (E.toEquiv.injective ((hm y).trans hy)))
      rw [Fin.val_castAdd, Fin.val_natAdd] at h
      omega
  obtain ⟨D', E', h₁, h₂, h₃⟩ := f'.exists_fibreCurve hq hinj hs hf'
  refine ⟨D', E', ⟨h₁, h₂, fun i => ?_⟩, fun l => ?_⟩
  · rw [hf']
    exact congrArg range (funext fun t => (h₃ (i, t)).symm)
  · rw [← h₃, Equiv.apply_symm_apply]

/-- **The domains of assembled maps, marked by three fibres, are glued** from the curves at the
vertices and from spheres, in the same way for all maps with one graph. -/
theorem exists_isPartGluing (hA : IsAssembly Γ m C f i j) {q : Fin 3 → OnePoint ℂ}
    (hq : Injective q) {D : StableNodalCurve g (h + n + 3 * d)}
    {E : Biholomorph D.carrier f.curve.carrier} (hE : f.IsFibreIso D q E) :
    ∃ (N' : Fin e → ℕ) (B : ∀ k, StableNodalCurve 0 (N' k))
      (β : ∀ k, Biholomorph (OnePoint ℂ) (B k).carrier)
      (joins : Set (Sym2 (Σ p, Fin (partMarks Γ m N N' p))))
      (leg : Fin (h + n + 3 * d) → Σ p, Fin (partMarks Γ m N N' p)),
      (∃ I, IsPartGluing E i j β joins leg I) ∧
      ∀ {C : ∀ v, StableNodalCurve (Γ.genus v) (N v)} {f : StableMap g (h + n) d}
        {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier},
        IsAssembly Γ m C f i j → ∃ (D : StableNodalCurve g (h + n + 3 * d))
          (E : Biholomorph D.carrier f.curve.carrier), f.IsFibreIso D q E ∧
            ∃ I, IsPartGluing E i j β joins leg I := by
  obtain ⟨p, hp, hfib⟩ := hA.exists_fibrePlace hq hE
  obtain ⟨M, hM, hmark⟩ := exists_markPlace hA.length_slots fun v => hA.exists_slotVertex_eq
  obtain ⟨P, hPl, hPr⟩ : ∃ P : Fin (h + n + 3 * d) → PartPoint Γ m N,
      (∀ y, P (Fin.castAdd _ y) = M y) ∧ ∀ l, P (Fin.natAdd _ l) = .inr (p l) :=
    ⟨fun l => Fin.addCases M (fun l => .inr (p l)) l, by simp, by simp⟩
  have h3 (k : Fin e) : ∃ t : Fin 3 → OnePoint ℂ, Injective t ∧ ∀ l, .inr (k, t l) ∈ range P := by
    have hroot (l) : ∃ z : OnePoint ℂ, OnePoint.map (· ^ (Γ.degree k : ℕ)) z = q l := by
      induction q l using OnePoint.rec with
      | infty => exact ⟨∞, rfl⟩
      | coe w =>
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (Γ.degree_pos k)
        exact ⟨z, congrArg _ hz⟩
    choose t ht using hroot
    refine ⟨t, fun l l' hl => hq (by rw [← ht, ← ht, hl]), fun l => ?_⟩
    obtain ⟨r, hr⟩ := (hE.fibre l).le (((hA.cover k).2.2 (t l)).trans (ht l))
    refine ⟨Fin.natAdd _ (finProdFinEquiv (l, r)), (hPr _).trans (congrArg _ ?_)⟩
    exact Sum.inr_injective (hA.bijective.1 (a₁ := .inr (p _)) (a₂ := .inr (k, t l))
      ((hp _).symm.trans hr))
  obtain ⟨N', B, β, joins, leg, hglue⟩ := FixedMaps.exists_isPartGluing hA.length_slots P
    (fun v x y hx => ⟨_, (hPl y).trans (hM v x y hx)⟩) h3
  have key {C f i j} (hA : IsAssembly Γ m C f i j) {D : StableNodalCurve g (h + n + 3 * d)}
      {E : Biholomorph D.carrier f.curve.carrier} (hE : f.IsFibreIso D q E)
      (h₂ : ∀ l, E.toEquiv (D.mark (Fin.natAdd (h + n) l)) = j (p l).1 (p l).2) :
      ∃ I, IsPartGluing E i j β joins leg I := hglue hA D E hE.nodePairs fun l => by
    induction l using Fin.addCases with
    | left y => rw [hE.mark, hPl, hmark hA]
    | right l => rw [h₂, hPr]; rfl
  exact ⟨N', B, β, joins, leg, key hA hE hp, fun hA => by
    obtain ⟨D, E, hE, hp⟩ := hfib hA
    exact ⟨D, E, hE, key hA hE hp⟩⟩

end GromovWitten.FixedMaps.IsAssembly
