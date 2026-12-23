/-
The types of fibre classes and the charts of Seifert vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Malnormal
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Small
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.VertexClasses
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Types
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.Vertex

/-!
# Types of fibre classes and charts of vertices

The group of a three-manifold with boundary acts on a tree of tori and maps to the group of a
closed manifold.  Let a Seifert vertex of the tree belong to a fibre class of the closed manifold:
its group and its edges are the stabiliser and the boundary tori of the class.  Then the types of
the class are the invariants of the charts of the vertex.

## Main definitions

* `UniversalPairing.IsClassVertex`: the vertex of a fibre class.

## Main results

* `UniversalPairing.IsSeifertVertex.exists_chart_at`: a chart with a given edge.
* `UniversalPairing.IsClassVertex.hasSeifertType_iff`: types and charts.
-/

open Function MulAction LowDimensionalTopology.SeifertBordered

namespace UniversalPairing

variable {X Γ V : Type*} [Group X] [Group Γ] [MulAction X V] {T : SimpleGraph V} {v w w' : V}
  {t u t₀ : X} {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- The elements that fix a translate of a point. -/
theorem smul_smul_eq_iff_conj_mem {B : Type*} [Group B] {e : stabilizer X v ≃* B} {a : V}
    {P : Subgroup B} (h : ∀ x : stabilizer X v, (x : X) • a = a ↔ e x ∈ P) (x z : stabilizer X v) :
    (z : X) • (x : X) • a = (x : X) • a ↔ (e x)⁻¹ * e z * e x ∈ P := by
  rw [← inv_smul_eq_iff, ← map_inv, ← map_mul, ← map_mul, ← h]
  simp [mul_smul]

/-- **A chart with a given edge.** -/
theorem IsSeifertVertex.exists_chart_at (hv : IsSeifertVertex T v t)
    (hadj : ∀ (x : X) {a b : V}, T.Adj a b → T.Adj (x • a) (x • b)) (hw : T.Adj v w) :
    ∃ (ε : Bool) (g r n : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ)
      (e : stabilizer X v ≃* BorderedGroup ε g n α β) (a : Fin n → V) (l : Fin n) (s : ℤˣ),
      LowDimensionalTopology.SeifertBordered.IsLarge ε g n α ∧ (∀ i, IsCoprime (α i : ℤ) (β i)) ∧
        (e.symm (fibre ^ (s : ℤ)) : X) = t ∧ IsSeifertChart T v e a ∧ a l = w := by
  obtain ⟨ε, g, r, n, α, β, e, a, hL, hco, rfl, ha⟩ := hv.exists_chart
  obtain ⟨l, k, rfl⟩ := ha.exists_smul_eq w hw
  refine ⟨ε, g, r, n, α, β, (MulAut.conj k⁻¹).trans e, fun m => (k : X) • a m, l, sign (e k), hL,
    hco, ?_, ⟨fun m => ?_, fun m x => ?_, fun m m' x hx => ?_, fun z hz => ?_⟩, rfl⟩
  · have h1 := congrArg e.symm (conj_fibre_bordered (e k))
    have h2 : ((sign (e k) : ℤˣ) : ℤ) * (sign (e k) : ℤˣ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [map_mul, map_mul, map_inv, e.symm_apply_apply, map_zpow] at h1
    rw [MulEquiv.symm_trans_apply, MulAut.conj_symm_apply, inv_inv, map_zpow, ← conj_zpow, h1,
      ← zpow_mul, h2, zpow_one]
  · have := hadj k (ha.adj m)
    rwa [k.2] at this
  · rw [smul_smul_eq_iff_conj_mem (ha.smul_eq_iff m)]
    simp
  · refine ha.eq_of_smul_eq m m' (k⁻¹ * x * k) ?_
    rw [Subgroup.coe_mul, Subgroup.coe_mul, mul_smul, mul_smul, Subgroup.coe_inv]
    exact inv_smul_eq_iff.2 hx
  · obtain ⟨m, x, rfl⟩ := ha.exists_smul_eq z hz
    exact ⟨m, x * k⁻¹, by rw [smul_smul]; simp⟩

/-- At a Seifert vertex different edges have different groups. -/
theorem IsSeifertVertex.eq_of_le (hv : IsSeifertVertex T v t) (hw : T.Adj v w) (hw' : T.Adj v w')
    (h : stabilizer X v ⊓ stabilizer X w ≤ stabilizer X w') : w = w' := by
  obtain ⟨ε, g, r, n, α, β, e, a, hL, -, -, ha⟩ := hv.exists_chart
  obtain ⟨l, x, rfl⟩ := ha.exists_smul_eq w hw
  obtain ⟨m, y, rfl⟩ := ha.exists_smul_eq w' hw'
  let z : stabilizer X v := e.symm (e x * periph l * (e x)⁻¹)
  have h1 : (z : X) • (x : X) • a l = (x : X) • a l := by
    rw [smul_smul_eq_iff_conj_mem (ha.smul_eq_iff l), e.apply_symm_apply]
    exact mem_peripheralSubgroup.2 ⟨1, 0, by group⟩
  have h2 := (smul_smul_eq_iff_conj_mem (ha.smul_eq_iff m) y z).1 (h ⟨z.2, h1⟩)
  obtain ⟨rfl, h3⟩ := eq_and_mem_of_conj_periph hL (b := e (y⁻¹ * x)) (j := l) (k := m) (p := 1)
    (q := 0) one_ne_zero (by
      convert h2 using 1
      simp [z, mul_assoc])
  have h4 := (ha.smul_eq_iff l _).2 h3
  rwa [Subgroup.coe_mul, mul_smul, Subgroup.coe_inv, inv_smul_eq_iff] at h4

variable (T) in
/-- **The vertex of a fibre class** `c` of `Γ`: the stabiliser of the class is the image of the
group of the vertex `v`, and its boundary tori are the images of the edges. -/
structure IsClassVertex (v : V) (f : X →* Γ) (c : PowerClass Γ) : Prop where
  map_stabilizer : (stabilizer X v).map f = stabilizer Γ c
  mem_boundaryFlats {F : Subgroup Γ} : F ∈ boundaryFlats (stabilizer Γ c) ↔
    ∃ a, T.Adj v a ∧ (stabilizer X v ⊓ stabilizer X a).map f = F

variable {f : X →* Γ}

/-- **Types and charts**: the types of a fibre class are the invariants of the charts of its
vertex. -/
theorem IsClassVertex.hasSeifertType_iff (h : IsClassVertex T v f (.mk (f t))) (hf : Injective f)
    (hv : IsSeifertVertex T v t₀) (hadj : ∀ (x : X) {a b : V}, T.Adj a b → T.Adj (x • a) (x • b))
    (h₂ : ∀ i, 2 ≤ α i) (hε : ε = false → g ≠ 0) :
    HasSeifertType ε g α β (f t) (f u) ↔
      ∃ (n : ℕ) (e : stabilizer X v ≃* BorderedGroup ε g n α β) (a : Fin n → V) (l : Fin n) (s : ℤˣ)
        (k : ℤ), LowDimensionalTopology.SeifertBordered.IsLarge ε g n α ∧ IsSeifertChart T v e a ∧
          (e.symm (fibre ^ (s : ℤ)) : X) = t ∧
          (e.symm (periph l ^ (s : ℤ) * fibre ^ k) : X) = u := by
  have hadj' : ∀ (x : stabilizer X v) {a : V}, T.Adj v a → T.Adj v ((x : X) • a) := fun x _ ha => by
    have := hadj x ha
    rwa [x.2] at this
  constructor
  · rintro ⟨hc, n, e₀, he₀, j, s, k, h1, h2⟩
    have hmk : PowerClass.mk (e₀ fibre) = .mk (f t) := by
      rw [← h1, map_zpow, PowerClass.mk_zpow _ s.ne_zero]
    have hr : (stabilizer X v).map f = e₀.range := by
      rw [h.map_stabilizer, he₀.range_eq, hmk]
    let e : stabilizer X v ≃* BorderedGroup ε g n α β :=
      (((stabilizer X v).equivMapOfInjective f hf).trans (MulEquiv.subgroupCongr hr)).trans
        (MonoidHom.ofInjective he₀.injective).symm
    have he : ∀ x, e₀ (e x) = f x := fun x =>
      congrArg Subtype.val ((MonoidHom.ofInjective he₀.injective).apply_symm_apply _)
    have he' : ∀ y, f (e.symm y) = e₀ y := fun y => by rw [← he, e.apply_symm_apply]
    have hL : LowDimensionalTopology.SeifertBordered.IsLarge ε g n α := by
      refine (isLarge_or_commute_sq (β := β) j.pos h₂ hε).resolve_right fun hsq => ?_
      obtain ⟨a, ha, b, hb, hab⟩ := hc.isLarge.exists_not_commute
      rw [← hmk, ← he₀.range_eq] at ha hb
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      exact hab (by simpa using (hsq a b).map e₀)
    have hedge : ∀ l : Fin n, ∃ a, T.Adj v a ∧
        (stabilizer X v ⊓ stabilizer X a).map f = (peripheralSubgroup l).map e₀ := fun l =>
      h.mem_boundaryFlats.1 ((he₀.mem_iff _).2 ⟨l, 1, by rw [map_one]; rfl⟩)
    choose a ha hal using hedge
    have hmem : ∀ (l : Fin n) (x : stabilizer X v), (x : X) • a l = a l ↔
        e x ∈ peripheralSubgroup l := fun l x => by
      rw [← Subgroup.mem_map_iff_mem he₀.injective, he, ← hal, Subgroup.mem_map_iff_mem hf]
      exact ⟨fun hx => ⟨x.2, hx⟩, fun hx => hx.2⟩
    refine ⟨n, e, a, j, s, k, hL, ⟨ha, hmem, fun l m x hx => ?_, fun w hw => ?_⟩,
      hf ((he' _).trans h1), hf ((he' _).trans h2)⟩
    · refine (eq_and_mem_of_conj_periph hL (b := e x) (p := 1) (q := 0) one_ne_zero ?_).1
      rw [zpow_one, zpow_zero, mul_one, ← e.apply_symm_apply (_ * _), ← hmem, ← hx,
        smul_smul_eq_iff_conj_mem (hmem l), e.apply_symm_apply]
      exact mem_peripheralSubgroup.2 ⟨1, 0, by group⟩
    · obtain ⟨l, x, hlx⟩ := (he₀.mem_iff _).1 (h.mem_boundaryFlats.2 ⟨w, hw, rfl⟩)
      refine ⟨l, e.symm x, hv.eq_of_le (hadj' _ (ha l)) hw fun z ⟨hz, hz'⟩ => ?_⟩
      have h3 := (smul_smul_eq_iff_conj_mem (hmem l) (e.symm x) ⟨z, hz⟩).1 hz'
      refine ((Subgroup.mem_map_iff_mem hf).1 (hlx ▸ ⟨_, h3, ?_⟩ :
        f z ∈ (stabilizer X v ⊓ stabilizer X w).map f)).2
      rw [← he ⟨z, hz⟩]
      simp [mul_assoc]
  · rintro ⟨n, e, a, l, s, k, hL, ha, rfl, rfl⟩
    let e₀ : BorderedGroup ε g n α β →* Γ :=
      f.comp ((stabilizer X v).subtype.comp e.symm.toMonoidHom)
    have he₀ : Injective e₀ := hf.comp (Subtype.val_injective.comp e.symm.injective)
    have hmk : PowerClass.mk (f (e.symm (fibre ^ (s : ℤ)))) = (PowerClass.mk fibre).map e₀ := by
      rw [PowerClass.map_mk, ← PowerClass.mk_zpow (e₀ fibre) s.ne_zero, ← map_zpow]
      rfl
    have hr : e₀.range = stabilizer Γ (PowerClass.mk (f (e.symm (fibre ^ (s : ℤ))))) := by
      rw [← h.map_stabilizer, MonoidHom.range_comp, MonoidHom.range_comp,
        MonoidHom.range_eq_top.2 e.symm.surjective, ← MonoidHom.range_eq_map,
        Subgroup.range_subtype]
    have hfib := (isFibreClass_iff_of_bordered (β := β) hL).2 rfl
    have key : ∀ j x, (stabilizer X v ⊓ stabilizer X ((e.symm x : X) • a j)).map f =
        (peripheralSubgroup j).map (e₀.comp (MulAut.conj x).toMonoidHom) := fun j x => by
      have h1 := smul_smul_eq_iff_conj_mem (ha.smul_eq_iff j) (e.symm x)
      rw [e.apply_symm_apply] at h1
      ext y
      constructor
      · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
        exact ⟨_, (h1 ⟨z, hz⟩).1 hz', by simp [e₀, mul_assoc]⟩
      · rintro ⟨p, hp, rfl⟩
        refine ⟨e.symm (x * p * x⁻¹), ⟨Subtype.prop _, (h1 _).2 ?_⟩, rfl⟩
        simpa [mul_assoc] using hp
    refine ⟨⟨fun h1 => hfib.ne_one (PowerClass.map_injective he₀ ?_), ?_⟩, n, e₀,
      ⟨he₀, ?_, fun F => ?_⟩, l, s, k, rfl, rfl⟩
    · rw [← hmk, h1, PowerClass.map_mk, map_one]
    · rw [← hr, MonoidHom.range_eq_map, isLarge_map_iff he₀]
      exact hfib.isLarge.mono le_top
    · rw [hr, hmk, PowerClass.map_mk]
    · rw [h.mem_boundaryFlats]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨j, x, rfl⟩ := ha.exists_smul_eq w hw
        exact ⟨j, e x, by rw [← key, e.symm_apply_apply]⟩
      · rintro ⟨j, x, rfl⟩
        exact ⟨_, hadj' _ (ha.adj j), key j x⟩

end UniversalPairing
