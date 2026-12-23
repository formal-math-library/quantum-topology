/-
The automorphisms of a map that is put together along a graph.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.RenumberJoined
import Canon.Lemmas.GromovWitten.CurveGraph.RenumberModuli
import Canon.Lemmas.GromovWitten.CurveGraph.SameCurve
import Canon.Lemmas.GromovWitten.CurveGraph.Uniqueness
import Canon.Lemmas.GromovWitten.FixedMaps.Stabilizer
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.PointIntegral

/-!
# The automorphisms of an assembled map

A curve is put together along a graph from stable curves at the vertices and from a sphere for every
edge.  A map of it is constant on the stable curves, and on the spheres it is `z ↦ z ^ d`, followed
by the parametrisation of a line.  An automorphism of the map consists of a renumbering of the
graph, of isomorphisms of the curves at the vertices, and of rotations of the spheres by roots of
unity.

## Main definitions

* `GromovWitten.CurveGraph.mapAutomorphisms`: the automorphisms of a curve that keep a map.
* `GromovWitten.CurveGraph.CoversLines`: the maps that are constant on the curves of the vertices
  and cover lines on the spheres.
* `GromovWitten.CurveGraph.Renumbering.Keeps`: the renumberings that keep the map.

## Main results

* `GromovWitten.CurveGraph.CoversLines.exists_isRenumbering`: the parts of an automorphism.
* `GromovWitten.CurveGraph.CoversLines.exists_mem_mapAutomorphisms`: the automorphism with given
  parts.
* `GromovWitten.CurveGraph.CoversLines.card_mapAutomorphisms`: the number of automorphisms.
-/

open Function Set Topology Canon.Models.RiemannSphereOnePoint
open StableMappingClass.Moduli
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.CurveGraph

open FixedMaps (endPoint turn)

/-- The **automorphisms of a curve with nodes** that keep a map of its normalisation. -/
def mapAutomorphisms {n : ℕ} {T : Type*} (D : NodalCurve n) (F : D.carrier → T) :
    Subgroup (Equiv.Perm D.carrier) where
  carrier := {σ | ∃ H : RiemannSurface.Biholomorph D.carrier D.carrier,
    Sym2.map H.toEquiv '' D.nodePairs = D.nodePairs ∧ (∀ y, H.toEquiv (D.mark y) = D.mark y) ∧
      (∀ x, F (H.toEquiv x) = F x) ∧ H.toEquiv = σ}
  one_mem' := ⟨biholRefl _, by simp [biholRefl], fun _ => rfl, fun _ => rfl, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨H, h₁, h₂, h₃, rfl⟩ ⟨H', h₁', h₂', h₃', rfl⟩
    refine ⟨biholTrans H' H, ?_, fun y => ?_, fun x => ?_, rfl⟩
    · conv_rhs => rw [← h₁, ← h₁', ← image_comp]
      exact congrArg (· '' _) (funext fun z => by rw [comp_apply, Sym2.map_map]; rfl)
    · exact (congrArg H.toEquiv (h₂' y)).trans (h₂ y)
    · exact (h₃ _).trans (h₃' x)
  inv_mem' := by
    rintro _ ⟨H, h₁, h₂, h₃, rfl⟩
    refine ⟨biholSymm H, ?_, fun y => H.toEquiv.symm_apply_eq.2 (h₂ y).symm, fun x => ?_, rfl⟩
    · conv_lhs => rw [← h₁, ← image_comp]
      simp [biholSymm, Sym2.map_map, comp_def]
    · exact (h₃ _).symm.trans (congrArg F (H.toEquiv.apply_symm_apply x))

variable {V E : Type} [DecidableEq V] {n : ℕ} {Γ : CurveGraph V E n}
  {C : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)} {D D' : NodalCurve n}
  {i : ∀ v, (C v).carrier → D.carrier} {j : E → OnePoint ℂ → D.carrier}

/-- An isomorphism carries the parts of a curve to parts. -/
theorem IsJoined.map (hJ : Γ.IsJoined C D i j)
    {H : RiemannSurface.Biholomorph D.carrier D'.carrier}
    (hn : Sym2.map H.toEquiv '' D.nodePairs = D'.nodePairs)
    (hm : ∀ y, H.toEquiv (D.mark y) = D'.mark y) :
    Γ.IsJoined C D' (fun v => H.toEquiv ∘ i v) fun k => H.toEquiv ∘ j k := by
  have hinj : Injective (Sym2.map H.toEquiv) := Sym2.map.injective H.toEquiv.injective
  refine ⟨fun v hv => ?_, fun k => ?_, ?_, fun z => ?_, fun v x y hv hx => ?_,
    fun y s hy hs => ?_⟩
  · exact ⟨H.mdifferentiable_toFun.comp (hJ.curve v hv).1,
      (biholHomeomorph H).isOpenEmbedding.comp (hJ.curve v hv).2⟩
  · exact ⟨H.mdifferentiable_toFun.comp (hJ.cover k).1,
      (biholHomeomorph H).isOpenEmbedding.comp (hJ.cover k).2⟩
  · refine (congrArg Bijective (funext ?_)).mp (H.toEquiv.bijective.comp hJ.bijective)
    rintro (p | p) <;> rfl
  · obtain ⟨w, rfl⟩ : ∃ w, Sym2.map H.toEquiv w = z := ⟨Sym2.map H.toEquiv.symm z, by
      rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id, id]⟩
    rw [← hn, hinj.mem_set_image, hJ.mem_nodePairs]
    refine or_congr (exists_congr fun v => and_congr_right fun hv => ?_) (or_congr
      (exists_congr fun v => exists_congr fun x => exists_congr fun s => and_congr_right fun hv =>
        and_congr_right fun _ => ?_) (exists_congr fun s => exists_congr fun t =>
          and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_))
    · rw [Sym2.map_comp, image_comp, hinj.mem_set_image]
    · rw [comp_apply, comp_apply, ← Sym2.map_mk, hinj.eq_iff]
    · rw [comp_apply, comp_apply, ← Sym2.map_mk, hinj.eq_iff]
  · rw [← hm, hJ.mark_curve v x y hv hx, comp_apply]
  · rw [← hm, hJ.mark_cover y s hy hs, comp_apply]

/-- The map `F` of a curve that is put together **covers lines**: it is constant on the curves of
the vertices, and on the sphere of an edge it is `z ↦ z ^ d`, followed by the parametrisation of a
line.  Lines that do not meet at their ends alone are equal, and the parametrisations are equal, or
one is the other one turned round. -/
structure CoversLines {T : Type*} (Γ : CurveGraph V E n)
    {C : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)} {D : NodalCurve n}
    (i : ∀ v, (C v).carrier → D.carrier) (j : E → OnePoint ℂ → D.carrier) (F : D.carrier → T)
    (place : V → T) (line : E → OnePoint ℂ → T) (d : E → ℕ) : Prop where
  curve : ∀ v, ¬ Γ.IsPoint v → ∀ x, F (i v x) = place v
  cover : ∀ k z, F (j k z) = line k (OnePoint.map (· ^ d k) z)
  pos : ∀ k, 0 < d k
  injective : ∀ k, Injective (line k)
  line_endPoint : ∀ k s, line k (endPoint s) = place (Γ.ends k s)
  exists_eq : ∀ k l z w, (∀ s, z ≠ endPoint s) → (∀ s, w ≠ endPoint s) → line k z = line l w →
    ∃ b, ∀ z, line l (turnRound b z) = line k z

/-- The renumbering `ρ` of a graph **keeps** the places, the lines and the degrees. -/
structure Renumbering.Keeps {T : Type*} (ρ : Renumbering V E V E)
    (place : V → T) (line : E → OnePoint ℂ → T) (d : E → ℕ) : Prop where
  place : ∀ v, place (ρ.vertex v) = place v
  line : ∀ k z, line (ρ.edge k) (turnRound (ρ.turned k) z) = line k z
  degree : ∀ k, d (ρ.edge k) = d k

variable {T : Type*} {F : D.carrier → T} {place : V → T} {line : E → OnePoint ℂ → T} {d : E → ℕ}

namespace CoversLines

/-- **An automorphism carries a sphere to a sphere** with the same degree, and it is a rotation by a
root of unity, up to a turn. -/
theorem exists_cover_eq (hF : Γ.CoversLines i j F place line d) (hJ : Γ.IsJoined C D i j)
    {H : RiemannSurface.Biholomorph D.carrier D.carrier}
    (hJ' : Γ.IsJoined C D (fun v => H.toEquiv ∘ i v) fun k => H.toEquiv ∘ j k)
    (hH : ∀ x, F (H.toEquiv x) = F x) (k : E) :
    ∃ l b, ∃ r : Circle, r ^ d k = 1 ∧ d l = d k ∧ (∀ z, line l (turnRound b z) = line k z) ∧
      ∀ z, H.toEquiv (j k z) = j l (turnRound b (turn r z)) := by
  -- it is carried to a sphere
  obtain ⟨l, hl⟩ : ∃ l, range (H.toEquiv ∘ j k) = range (j l) := by
    obtain ⟨v, hv, x, hx⟩ | ⟨l, w, hw⟩ := hJ.exists_part (H.toEquiv (j k ∞))
    · exfalso
      have h (z) : line k (OnePoint.map (· ^ d k) z) = place v := by
        obtain ⟨y, hy⟩ := hJ.connectedComponent_curve_subset hv x (by
          rw [hx]
          exact (hJ'.connectedComponent_cover k ∞).superset (mem_range_self z))
        rw [← hF.cover, ← hH, ← hF.curve v hv y, hy]
        rfl
      simpa [(hF.pos k).ne'] using hF.injective k ((h ∞).trans (h ((0 : ℂ) : OnePoint ℂ)).symm)
    · refine ⟨l, ?_⟩
      rw [← hJ.connectedComponent_cover l w, hw]
      exact (hJ'.connectedComponent_cover k ∞).symm
  obtain ⟨φ, hφ⟩ := exists_biholomorph_of_range_eq (hJ'.cover k).1 (hJ'.cover k).2 (hJ.cover l).1
    (hJ.cover l).2 hl
  have hφ' (z) : line l (OnePoint.map (· ^ d l) (φ.toEquiv z)) =
      line k (OnePoint.map (· ^ d k) z) := by
    rw [← hF.cover, hφ, ← hF.cover, ← hH (j k z)]
    rfl
  -- the lines are equal
  obtain ⟨b, hb⟩ : ∃ b, ∀ z, line l (turnRound b z) = line k z := by
    obtain ⟨z, hz⟩ := ((finite_range endPoint).union
      ((finite_range endPoint).preimage φ.toEquiv.injective.injOn)).infinite_compl.nonempty
    refine hF.exists_eq k l _ _ (fun s h => ?_) (fun s h => ?_) (hφ' z).symm
    · exact hz (.inl ⟨s, ((FixedMaps.map_pow_eq_endPoint_iff (hF.pos k)).1 h).symm⟩)
    · exact hz (.inr ⟨s, ((FixedMaps.map_pow_eq_endPoint_iff (hF.pos l)).1 h).symm⟩)
  have hψ (z) : OnePoint.map (· ^ d l) (turnRound b (φ.toEquiv z)) = OnePoint.map (· ^ d k) z := by
    rw [map_pow_turnRound b (hF.pos l).ne', hF.injective l ((hφ' z).trans (hb _).symm),
      turnRound_turnRound]
  -- the degrees are equal
  let ψ : OnePoint ℂ ≃ OnePoint ℂ := φ.toEquiv.trans (.ofBijective _ (bijective_turnRound b))
  have hd : d l = d k := by
    have h₁ := FixedMaps.ncard_preimage_eq (K := Unit) (F := OnePoint.map (· ^ d k))
      (j := fun _ => id) (δ := fun _ => d k) (fun _ => hF.pos k) (fun p q h => Prod.ext rfl h)
      (fun _ _ => rfl) one_ne_zero fun x _ => ⟨(), x, rfl⟩
    have h₂ := FixedMaps.ncard_preimage_eq (K := Unit) (F := OnePoint.map (· ^ d k))
      (j := fun _ => ψ.symm) (δ := fun _ => d l) (fun _ => hF.pos l)
      (fun p q h => Prod.ext rfl (ψ.symm.injective h))
      (fun _ z => (hψ _).symm.trans (congrArg _ (ψ.apply_symm_apply z))) one_ne_zero
      fun x _ => ⟨(), ψ x, ψ.symm_apply_apply x⟩
    simpa using h₂.symm.trans h₁
  obtain ⟨r, hr, h⟩ := FixedMaps.exists_eq_turn (hF.pos k)
    (ψ := fun z => turnRound b (φ.toEquiv z))
    ((isOpenEmbedding_turnRound b).continuous.comp φ.mdifferentiable_toFun.continuous) fun z => by
      rw [← hψ z, hd]
  refine ⟨l, b, r, hr, hd, hb, fun z => ?_⟩
  rw [← congrFun h z, turnRound_turnRound, hφ]
  rfl

variable (hF : Γ.CoversLines i j F place line d) (hJ : Γ.IsJoined C D i j)

include hF hJ

/-- An automorphism carries the ends of spheres to ends. -/
theorem exists_end_eq {σ : Equiv.Perm D.carrier} (hσ : σ ∈ mapAutomorphisms D F) (s : E × Bool) :
    ∃ t : E × Bool, j t.1 (endPoint t.2) = σ (j s.1 (endPoint s.2)) := by
  obtain ⟨H, hn, hm, hH, rfl⟩ := hσ
  obtain ⟨l, b, r, -, -, -, h⟩ := hF.exists_cover_eq hJ (hJ.map hn hm) hH s.1
  exact ⟨(l, s.2 ^^ b), by rw [h, FixedMaps.turn_endPoint, turnRound_endPoint]⟩

/-- **The parts of an automorphism**: a renumbering of the graph, isomorphisms of the curves at the
vertices, and rotations of the spheres. -/
theorem exists_isRenumbering (hpt : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v)
    {σ : Equiv.Perm D.carrier} (hσ : σ ∈ mapAutomorphisms D F) :
    ∃ (ρ : Renumbering V E V E) (hρ : IsRenumbering ρ Γ Γ), ρ.Keeps place line d ∧
      (∀ v, ¬ Γ.IsPoint v →
        ∃ φ : RiemannSurface.Biholomorph (C v).carrier (C (ρ.vertex v)).carrier,
          (∀ x, i _ (φ.toEquiv x) = σ (i v x)) ∧
          Sym2.map φ.toEquiv '' (C v).nodePairs = (C (ρ.vertex v)).nodePairs ∧
          ∀ x, (C (ρ.vertex v)).mark (hρ.label v x) = φ.toEquiv ((C v).mark x)) ∧
      ∀ k, ∃ r : Circle, r ^ d k = 1 ∧
        ∀ z, σ (j k z) = j (ρ.edge k) (turnRound (ρ.turned k) (turn r z)) := by
  have hends : (range fun s : E × Bool => σ (j s.1 (endPoint s.2))) =
      range fun s : E × Bool => j s.1 (endPoint s.2) := by
    refine Subset.antisymm (range_subset_iff.2 fun s => hF.exists_end_eq hJ hσ s)
      (range_subset_iff.2 fun s => ?_)
    obtain ⟨t, ht⟩ := hF.exists_end_eq hJ (inv_mem hσ) s
    exact ⟨t, (congrArg σ ht).trans (σ.apply_symm_apply _)⟩
  obtain ⟨H, hn, hm, hH, rfl⟩ := hσ
  have hJ' := hJ.map hn hm
  obtain ⟨ρ, hρ, hκ, hφ⟩ := hJ'.exists_isRenumbering hJ hpt hpt hends
  have hcover (k) : ∃ r : Circle, r ^ d k = 1 ∧ d (ρ.edge k) = d k ∧
      (∀ z, line (ρ.edge k) (turnRound (ρ.turned k) z) = line k z) ∧
        ∀ z, H.toEquiv (j k z) = j (ρ.edge k) (turnRound (ρ.turned k) (turn r z)) := by
    obtain ⟨l, b, r, hr, hd, hl, h⟩ := hF.exists_cover_eq hJ hJ' hH k
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hJ.injective_end (a₁ := ρ.newEnd (k, false)) (a₂ := (l, b))
      ((hκ _).trans ((h _).trans (by simp [FixedMaps.turn_endPoint]))))
    rw [Bool.false_xor] at h₂
    exact ⟨r, hr, h₁ ▸ hd, h₁ ▸ h₂ ▸ hl, h₁ ▸ h₂ ▸ h⟩
  refine ⟨ρ, hρ, ⟨fun v => ?_, fun k => ?_, fun k => ?_⟩, hφ, fun k => ?_⟩
  · by_cases hv : Γ.IsPoint v
    · obtain ⟨s, rfl⟩ := hpt v hv
      obtain ⟨-, -, -, h, -⟩ := hcover s.1
      rw [← hρ.slotVertex, Renumbering.slot_inl, slotVertex_inl, slotVertex_inl, ← hF.line_endPoint,
        ← hF.line_endPoint, ← h, turnRound_endPoint]
      rfl
    · obtain ⟨φ, hφ, -⟩ := hφ v hv
      obtain ⟨x⟩ := nonempty_carrier (C v)
      rw [← hF.curve _ (mt hρ.isPoint_iff.1 hv) (φ.toEquiv x), hφ, ← hF.curve v hv x, comp_apply,
        hH]
  · obtain ⟨-, -, -, h, -⟩ := hcover k
    exact h
  · obtain ⟨-, -, h, -⟩ := hcover k
    exact h
  · obtain ⟨r, hr, -, -, h⟩ := hcover k
    exact ⟨r, hr, h⟩

/-- **The automorphism with given parts.** -/
theorem exists_mem_mapAutomorphisms (hpt : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v)
    {ρ : Renumbering V E V E} (hρ : IsRenumbering ρ Γ Γ) (hρ' : ρ.Keeps place line d)
    {φ : ∀ v, (C v).carrier → (C (ρ.vertex v)).carrier}
    (hφ : ∀ v, ¬ Γ.IsPoint v →
      ∃ e : RiemannSurface.Biholomorph (C v).carrier (C (ρ.vertex v)).carrier,
        Sym2.map e.toEquiv '' (C v).nodePairs = (C (ρ.vertex v)).nodePairs ∧
        (∀ x, (C (ρ.vertex v)).mark (hρ.label v x) = e.toEquiv ((C v).mark x)) ∧
        ⇑e.toEquiv = φ v)
    {r : E → Circle} (hr : ∀ k, r k ^ d k = 1) :
    ∃ σ ∈ mapAutomorphisms D F, (∀ v, ¬ Γ.IsPoint v → ∀ x, σ (i v x) = i _ (φ v x)) ∧
      ∀ k z, σ (j k z) = j (ρ.edge k) (turnRound (ρ.turned k) (turn (r k) z)) := by
  have hJ' := hρ.isJoined hJ hφ
  obtain ⟨H, hn, hm, hi, hj⟩ := hJ.exists_isIso hJ' hpt (φ := fun v => id)
    (fun v _ => ⟨biholRefl _, isNodalIso_refl _, rfl⟩)
    (fun k => ⟨⟨turn (r k), turn (r k)⁻¹, FixedMaps.turn_inv_turn _, FixedMaps.turn_turn_inv _⟩,
      FixedMaps.mdifferentiable_turn _, FixedMaps.mdifferentiable_turn _⟩)
    fun k s => FixedMaps.turn_endPoint _ _
  refine ⟨H.toEquiv, ⟨H, hn, hm, fun x => ?_, rfl⟩, hi, hj⟩
  obtain ⟨v, hv, x, rfl⟩ | ⟨k, z, rfl⟩ := hJ.exists_part x
  · rw [hi v hv, hF.curve v hv]
    exact (hF.curve _ (mt hρ.isPoint_iff.1 hv) _).trans (hρ'.place v)
  · have hz : OnePoint.map (· ^ d k) (turn (r k) z) = OnePoint.map (· ^ d k) z := by
      induction z using OnePoint.rec with
      | infty => rfl
      | coe z => simp [mul_pow, ← Circle.coe_pow, hr]
    rw [hj, hF.cover, ← hρ'.line, ← hz, ← map_pow_turnRound _ (hF.pos k).ne', ← hρ'.degree]
    exact hF.cover _ _

variable (Γ i j) in
/-- The bijection `σ` of a curve renumbers its parts by `ρ`. -/
structure Renumbers (σ : Equiv.Perm D.carrier) (ρ : Renumbering V E V E) : Prop where
  isRenumbering : IsRenumbering ρ Γ Γ
  curve : ∀ v, ¬ Γ.IsPoint v → ∀ x, σ (i v x) ∈ range (i (ρ.vertex v))
  cover : ∀ s : E × Bool,
    σ (j s.1 (endPoint s.2)) = j (ρ.newEnd s).1 (endPoint (ρ.newEnd s).2)

omit hF in
theorem Renumbers.unique (hpt : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v)
    {σ : Equiv.Perm D.carrier} {ρ ρ' : Renumbering V E V E} (h : Renumbers Γ i j σ ρ)
    (h' : Renumbers Γ i j σ ρ') : ρ = ρ' := by
  have hends (s) : ρ.newEnd s = ρ'.newEnd s :=
    hJ.injective_end ((h.cover s).symm.trans (h'.cover s))
  refine Renumbering.ext (Equiv.ext fun v => ?_)
    (Equiv.ext fun k => congrArg Prod.fst (hends (k, false)))
    (funext fun k => by simpa using congrArg Prod.snd (hends (k, false)))
  by_cases hv : Γ.IsPoint v
  · obtain ⟨s, rfl⟩ := hpt v hv
    rw [← h.isRenumbering.slotVertex, ← h'.isRenumbering.slotVertex, Renumbering.slot_inl,
      Renumbering.slot_inl, hends]
  · obtain ⟨x⟩ := nonempty_carrier (C v)
    obtain ⟨y, hy⟩ := h.curve v hv x
    obtain ⟨y', hy'⟩ := h'.curve v hv x
    exact congrArg (fun p : {v // ¬ Γ.IsPoint v} => p.1) (congrArg Sigma.fst (Sum.inl_injective
      (hJ.bijective.1 (a₁ := .inl ⟨⟨_, mt h.isRenumbering.isPoint_iff.1 hv⟩, y⟩)
        (a₂ := .inl ⟨⟨_, mt h'.isRenumbering.isPoint_iff.1 hv⟩, y'⟩) (hy.trans hy'.symm))))

omit hF hJ in
theorem Renumbers.mul {σ σ' : Equiv.Perm D.carrier} {ρ ρ' : Renumbering V E V E}
    (h : Renumbers Γ i j σ ρ) (h' : Renumbers Γ i j σ' ρ') :
    Renumbers Γ i j (σ * σ') (ρ * ρ') where
  isRenumbering := h'.isRenumbering.trans h.isRenumbering
  curve v hv x := by
    obtain ⟨y, hy⟩ := h'.curve v hv x
    rw [Equiv.Perm.mul_apply, ← hy]
    exact h.curve _ (mt h'.isRenumbering.isPoint_iff.1 hv) y
  cover s := by
    rw [Equiv.Perm.mul_apply, h'.cover, h.cover]
    simp [Renumbering.mul_eq, Renumbering.newEnd]

/-- **The automorphisms that do not renumber the parts** are those of the curves at the vertices and
the rotations of the spheres. -/
theorem card_renumbers_one [Fintype V] [Fintype E]
    (hpt : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v) :
    Nat.card {σ : mapAutomorphisms D F // Renumbers Γ i j σ.1 1} =
      (∏ v, Nat.card (automorphisms (C v))) * ∏ k, d k := by
  classical
  let R (σ : mapAutomorphisms D F) (p : (∀ v : {v // ¬ Γ.IsPoint v}, automorphisms (C v)) ×
      ∀ k, {r : Circle // r ^ d k = 1}) : Prop :=
    (∀ v x, σ.1 (i v.1 x) = i v.1 ((p.1 v).1 x)) ∧ ∀ k z, σ.1 (j k z) = j k (turn (p.2 k).1 z)
  have hlabel (h : IsRenumbering 1 Γ Γ) (v) (hv : ¬ Γ.IsPoint v) : h.label v = Equiv.refl _ :=
    h.label_eq hv fun x s hs => by
      rcases s with s | y
      · exact hs.trans (by simp [Renumbering.one_eq, Renumbering.newEnd])
      · exact hs
  have h₁ (σ : {σ : mapAutomorphisms D F // Renumbers Γ i j σ.1 1}) : ∃ p, R σ.1 p := by
    obtain ⟨ρ, hρ, -, hφ, hr⟩ := hF.exists_isRenumbering hJ hpt σ.1.2
    obtain rfl : ρ = 1 := Renumbers.unique hJ hpt ⟨hρ, fun v hv x => by
      obtain ⟨φ, hφ, -⟩ := hφ v hv
      exact ⟨_, hφ x⟩, fun s => by
      obtain ⟨r, -, hr⟩ := hr s.1
      rw [hr, FixedMaps.turn_endPoint, turnRound_endPoint]
      rfl⟩ σ.2
    choose φ hφ hn hm using fun v : {v // ¬ Γ.IsPoint v} => hφ v v.2
    choose r hr hj using hr
    exact ⟨⟨fun v => ⟨_, φ v, ⟨hn v, fun x => by
      have := hm v x
      rwa [hlabel hρ v v.2] at this⟩, rfl⟩, fun k => ⟨r k, hr k⟩⟩, fun v x => (hφ v x).symm, hj⟩
  have h₂ (p) : ∃ σ : {σ : mapAutomorphisms D F // Renumbers Γ i j σ.1 1}, R σ.1 p := by
    have hρ : IsRenumbering 1 Γ Γ := .refl Γ
    let φ (v) : (C v).carrier → (C v).carrier :=
      if hv : ¬ Γ.IsPoint v then (p.1 ⟨v, hv⟩).1 else id
    have hφ (v) (hv : ¬ Γ.IsPoint v) : (p.1 ⟨v, hv⟩).1 = φ v := by simp [φ, hv]
    obtain ⟨σ, hσ, hi, hj⟩ := hF.exists_mem_mapAutomorphisms hJ hpt hρ
      ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ (φ := φ) (fun v hv => by
        obtain ⟨e, he, hp⟩ := (p.1 ⟨v, hv⟩).2
        exact ⟨e, he.1, fun x => by rw [hlabel hρ v hv]; exact he.2 x,
          (congrArg _ hp).trans (hφ v hv)⟩)
      (r := fun k => (p.2 k).1) fun k => (p.2 k).2
    refine ⟨⟨⟨σ, hσ⟩, hρ, fun v hv x => ⟨_, (hi v hv x).symm⟩, fun s => ?_⟩, fun v x => ?_, hj⟩
    · rw [hj, FixedMaps.turn_endPoint, turnRound_endPoint]
      rfl
    · exact (hi v v.2 x).trans (congrArg (i v.1) (congrFun (hφ v v.2).symm x))
  have h₃ {σ σ' p} (h : R σ p) (h' : R σ' p) : σ = σ' := by
    refine Subtype.ext (Equiv.ext fun x => ?_)
    obtain ⟨⟨v, x⟩ | ⟨k, z⟩, rfl⟩ := hJ.bijective.2 x
    exacts [(h.1 v x).trans (h'.1 v x).symm, (h.2 k z).trans (h'.2 k z).symm]
  have h₄ {σ p p'} (h : R σ p) (h' : R σ p') : p = p' := by
    refine Prod.ext (funext fun v => Subtype.ext (Equiv.ext fun x => ?_))
      (funext fun k => Subtype.ext (Circle.coe_injective ?_))
    · exact (hJ.curve v v.2).2.injective ((h.1 v x).symm.trans (h'.1 v x))
    · have := (hJ.cover k).2.injective ((h.2 k ((1 : ℂ) : OnePoint ℂ)).symm.trans (h'.2 k _))
      simpa using OnePoint.coe_injective this
  have key {g' n' : ℕ} (B : StableNodalCurve g' n') (hg : g' = 0) (hn : n' = 3) :
      Nat.card (automorphisms B) = 1 := by
    subst hg hn
    exact (automorphismCount_eq_card (smooth_of_zero_three B).1).symm.trans
      (automorphismCount_zero_three B)
  have h₅ : ∏ v : {v // Γ.IsPoint v}, Nat.card (automorphisms (C v)) = 1 :=
    Finset.prod_eq_one fun v _ => key _ (by
      obtain ⟨_, hv⟩ := v
      obtain ⟨s, rfl⟩ := hpt _ hv
      exact genus_eq_zero_of_isPoint hv) (if_pos v.2)
  choose f hf using h₁
  rw [Nat.card_congr (.ofBijective f ⟨fun σ σ' h => Subtype.ext (h₃ (hf σ) (h ▸ hf σ')),
    fun p => ?_⟩), Nat.card_prod, Nat.card_pi, Nat.card_pi,
    ← Fintype.prod_subtype_mul_prod_subtype Γ.IsPoint fun v => Nat.card (automorphisms (C v)), h₅,
    one_mul]
  · exact congrArg _ (Finset.prod_congr rfl fun k _ => FixedMaps.card_circle_pow_eq_one (hF.pos k))
  · obtain ⟨σ, hσ⟩ := h₂ p
    exact ⟨σ, h₄ (hf σ) hσ⟩

/-- **The number of automorphisms** of a map that is put together along a graph: they consist of a
renumbering of the graph that keeps the map and the curves, of automorphisms of the curves, and of
rotations of the spheres. -/
theorem card_mapAutomorphisms [Fintype V] [Fintype E]
    (hpt : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v) :
    Nat.card (mapAutomorphisms D F) =
      Nat.card {ρ : Renumbering V E V E // ρ.Keeps place line d ∧ ∃ hρ : IsRenumbering ρ Γ Γ,
        hρ.homeomorph (fun v => .mk (C v)) = fun v => .mk (C v)} *
      ((∏ v, Nat.card (automorphisms (C v))) * ∏ k, d k) := by
  have h₁ (σ : mapAutomorphisms D F) : ∃ ρ, Renumbers Γ i j σ.1 ρ ∧ ρ.Keeps place line d ∧
      ∃ hρ : IsRenumbering ρ Γ Γ, hρ.homeomorph (fun v => .mk (C v)) = fun v => .mk (C v) := by
    obtain ⟨ρ, hρ, hK, hφ, hr⟩ := hF.exists_isRenumbering hJ hpt σ.2
    refine ⟨ρ, ⟨hρ, fun v hv x => ?_, fun s => ?_⟩, hK, hρ, funext fun v => ?_⟩
    · obtain ⟨φ, hφ, -⟩ := hφ v hv
      exact ⟨_, hφ x⟩
    · obtain ⟨r, -, hr⟩ := hr s.1
      rw [hr, FixedMaps.turn_endPoint, turnRound_endPoint]
      rfl
    · obtain ⟨v, rfl⟩ := ρ.vertex.surjective v
      rw [hρ.homeomorph_apply]
      by_cases hv : Γ.IsPoint v
      · have := subsingleton_moduli (hρ.isPoint_iff.2 hv) ((hρ.genus v).trans (by
          obtain ⟨s, rfl⟩ := hpt v hv
          exact genus_eq_zero_of_isPoint hv))
        exact Subsingleton.elim _ _
      · obtain ⟨φ, -, hφ⟩ := hφ v hv
        exact (FixedMaps.relabelModuli_mk_eq_iff _ _).2 ⟨φ, hφ⟩
  choose f hf hf' using h₁
  let Φ : mapAutomorphisms D F →* Renumbering V E V E :=
    .mk' f fun σ τ => (hf _).unique hJ hpt ((hf σ).mul (hf τ))
  rw [← hF.card_renumbers_one hJ hpt, ← Φ.ker.card_mul_index, Subgroup.index_ker, mul_comm]
  congr 1
  · refine Nat.card_congr (Equiv.subtypeEquivRight fun ρ => ⟨?_, fun h => ?_⟩)
    · rintro ⟨σ, rfl⟩
      exact hf' σ
    · obtain ⟨hK, hρ, h⟩ := h
      choose φ hφ using fun v => (FixedMaps.relabelModuli_mk_eq_iff _ _).1
        ((hρ.homeomorph_apply _ v).symm.trans (congrFun h (ρ.vertex v)))
      obtain ⟨σ, hσ, hi, hj⟩ := hF.exists_mem_mapAutomorphisms hJ hpt hρ hK
        (φ := fun v => (φ v).toEquiv) (fun v _ => ⟨φ v, (hφ v).1, (hφ v).2, rfl⟩)
        (r := fun _ => 1) fun _ => one_pow _
      refine ⟨⟨σ, hσ⟩, (hf _).unique hJ hpt ⟨hρ, fun v hv x => ⟨_, (hi v hv x).symm⟩, fun s => ?_⟩⟩
      rw [hj, FixedMaps.turn_one, turnRound_endPoint]
      rfl
  · refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ⟨fun h => ?_, fun h => ?_⟩)
    · exact MonoidHom.mem_ker.1 h ▸ hf σ
    · exact MonoidHom.mem_ker.2 ((hf σ).unique hJ hpt h)

end CoversLines

end GromovWitten.CurveGraph
