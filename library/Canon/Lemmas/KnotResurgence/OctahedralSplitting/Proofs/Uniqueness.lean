/-
An octahedral splitting is determined by its diagonals.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.OctahedralData
import Canon.Published3.Triangulation.Isomorphism

/-!
# The diagonals determine an octahedral splitting

Two octahedral splittings of the complement of one fundamental shadow link that cut the octahedra
along the same diagonals are isomorphic triangulations: what lies across a side of a tetrahedron,
and how, can be read from the strands at its vertices.

## Main results

* `SpineCalculus.OctahedralData.isOctahedralSplitting`: tetrahedra ordered by their strands make an
  octahedral splitting.
* `SpineCalculus.OctahedralData.nonempty_triangulationIso`: the diagonals determine it.
-/

noncomputable section

open Finset TuraevViro FundamentalShadowLink GluedTetrahedra Published3

namespace SpineCalculus.OctahedralData

variable {g : ℕ} {D : FundamentalShadowLink g} {M M' : Type*} [TopologicalSpace M]
  [TopologicalSpace M'] {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} {z : T.Tet → ℂ}
  {z' : T'.Tet → ℂ}

/-- The orderings of the tetrahedra by their strands make an octahedral splitting. -/
theorem isOctahedralSplitting (O : OctahedralData D T z) : D.IsOctahedralSplitting T z := by
  have hends (t : T.Tet) (m : Fin 4) :
      (O.strand t (O.place t m) = diagonalEnd (O.diag (O.octa t).1) ↔ m = 0) ∧
        (O.strand t (O.place t m) = diagonalEnd (O.diag (O.octa t).1) + 3 ↔ m = 1) := by
    rw [O.strand_place]
    exact ⟨(row_injective _ _).eq_iff (b := 0), (row_injective _ _).eq_iff (b := 1)⟩
  have hside (t : T.Tet) (m : Fin 4) : (univ.erase (O.place t m)).image (O.strand t) =
      (univ.erase m).image (row (O.diag (O.octa t).1) (O.octa t).2) := by
    rw [show univ.erase (O.place t m) = (univ.erase m).image (O.place t) by
      rw [image_erase (O.place t).injective, image_univ_equiv], image_image]
    exact image_congr fun x _ => O.strand_place t x
  refine ⟨O.oriented, O.octa, O.diag, O.strand, fun t => ⟨O.strand_injective t, ?_,
    fun a b hab ha hb => ?_, fun a => ?_⟩⟩
  · have h : univ.image (O.strand t) = univ.image (row (O.diag (O.octa t).1) (O.octa t).2) := by
      conv_lhs => rw [← image_univ_equiv (O.place t), image_image]
      exact image_congr fun x _ => O.strand_place t x
    rw [h]
    have : ∀ d k, univ.image (row d k) = {diagonalEnd d, diagonalEnd d + 3,
        equator (diagonalEnd d) k, equator (diagonalEnd d) (k + 1)} := by decide +kernel
    exact this _ _
  · obtain ⟨m, rfl⟩ := (O.place t).surjective a
    obtain ⟨m', rfl⟩ := (O.place t).surjective b
    obtain rfl := (hends t m).1.1 ha
    obtain rfl := (hends t m').2.1 hb
    exact O.shape t
  · obtain ⟨m, rfl⟩ := (O.place t).surjective a
    refine ⟨fun h h' => ?_, fun h => ⟨fun i hi => ?_, fun hi => ?_⟩⟩
    · exact O.inner t m (fun e => h ((hends t m).1.2 e)) fun e => h' ((hends t m).2.2 e)
    · exact O.corner t m i (h.imp (hends t m).1.1 (hends t m).2.1) ((hside t m).symm.trans hi)
    · exact O.hexagon t m (h.imp (hends t m).1.1 (hends t m).2.1)
        fun i e => hi i ((hside t m).trans e)

/-- The place of the next tetrahedron and the map of places across a side through the diagonal. -/
theorem inner_unique : ∀ (d : Fin 3) (k k' m : Fin 4) (ρ : Equiv.Perm (Fin 4)), m ≠ 0 → m ≠ 1 →
    (∀ b, b ≠ m → row d k' (ρ b) = row d k b) → Equiv.Perm.sign ρ = -1 →
      k' = (if m = 2 then k + 1 else k - 1) ∧ ρ = Equiv.swap 2 3 := by
  decide +kernel

/-- A face of an octahedron is a side of only one of its tetrahedra. -/
theorem face_unique : ∀ (d : Fin 3) (k k' m m' : Fin 4),
    (univ.erase m).image (row d k) = (univ.erase m').image (row d k') →
      (∀ x ∈ (univ.erase m).image (row d k), x + 3 ∉ (univ.erase m).image (row d k)) →
        k = k' ∧ m = m' := by
  decide +kernel

/-- No side off an end of the diagonal contains opposite strands. -/
theorem add_three_notMem_side : ∀ (d : Fin 3) (k m : Fin 4), m = 0 ∨ m = 1 →
    ∀ x ∈ (univ.erase m).image (row d k), x + 3 ∉ (univ.erase m).image (row d k) := by
  decide +kernel

/-- The map of places across a side. -/
def placeMap (O : OctahedralData D T z) (t : T.Tet) (m : Fin 4) : Equiv.Perm (Fin 4) :=
  (O.place (T.neighbourSide t (O.place t m)).1)⁻¹ * T.gluingPerm t (O.place t m) * O.place t

theorem placedStrand_neighbour (O : OctahedralData D T z) (t : T.Tet) (m b : Fin 4) :
    placedStrand O.diag (O.octa (T.neighbourSide t (O.place t m)).1)
        (O.place (T.neighbourSide t (O.place t m)).1)
        (T.gluingPerm t (O.place t m) (O.place t b)) =
      row (O.diag (O.octa (T.neighbourSide t (O.place t m)).1).1)
        (O.octa (T.neighbourSide t (O.place t m)).1).2 (O.placeMap t m b) :=
  rfl

theorem sign_placeMap (O : OctahedralData D T z) (t : T.Tet) (m : Fin 4) (h0 : m ≠ 0)
    (h1 : m ≠ 1) : Equiv.Perm.sign (O.placeMap t m) = -1 := by
  rw [placeMap, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv,
    O.oriented.sign_gluingPerm, O.sign_place (T.neighbourSide t (O.place t m)).1,
    (O.inner t m h0 h1).1, ← O.sign_place t]
  simp

/-- The strands on a face of an octahedron determine the tetrahedron and the places. -/
theorem outer_unique {d : Fin 3} {k k' m : Fin 4} {ρ ρ' : Equiv.Perm (Fin 4)}
    (h : ∀ b, b ≠ m → row d k (ρ b) = row d k' (ρ' b)) {F : Finset (Fin 6)}
    (hF : ∀ b, b ≠ m → row d k (ρ b) ∈ F) (h3 : ∀ x ∈ F, x + 3 ∉ F) : k = k' ∧ ρ = ρ' := by
  have himage (k : Fin 4) (ρ : Equiv.Perm (Fin 4)) : (univ.erase (ρ m)).image (row d k) =
      (univ.erase m).image fun b => row d k (ρ b) := by
    rw [show univ.erase (ρ m) = (univ.erase m).image ρ by
      rw [image_erase ρ.injective, image_univ_equiv], image_image]
    rfl
  have hsub : ∀ x ∈ (univ.erase (ρ m)).image (row d k), x ∈ F := fun x hx => by
    obtain ⟨b, hb, rfl⟩ := mem_image.1 (himage k ρ ▸ hx)
    exact hF b (mem_erase.1 hb).1
  obtain ⟨rfl, hm⟩ := face_unique d k k' (ρ m) (ρ' m) (by
    rw [himage, himage]
    exact image_congr fun b hb => h b (mem_erase.1 (mem_coe.1 hb)).1)
    fun x hx h' => h3 x (hsub x hx) (hsub _ h')
  refine ⟨rfl, Equiv.ext fun b => ?_⟩
  by_cases hb : b = m
  · rw [hb, hm]
  · exact row_injective d k (h b hb)

/-- Across a side through the diagonal. -/
theorem neighbour_inner (O : OctahedralData D T z) (t : T.Tet) {m : Fin 4} (h0 : m ≠ 0)
    (h1 : m ≠ 1) : O.octa (T.neighbourSide t (O.place t m)).1 =
        ((O.octa t).1, if m = 2 then (O.octa t).2 + 1 else (O.octa t).2 - 1) ∧
      O.placeMap t m = Equiv.swap 2 3 := by
  obtain ⟨ho, hv⟩ := O.inner t m h0 h1
  have := inner_unique (O.diag (O.octa t).1) (O.octa t).2
    (O.octa (T.neighbourSide t (O.place t m)).1).2 m (O.placeMap t m) h0 h1 (fun b hb => ?_)
    (O.sign_placeMap t m h0 h1)
  · exact ⟨Prod.ext ho this.1, this.2⟩
  · have e := hv (O.place t b) ((O.place t).injective.ne hb)
    rw [placedStrand_neighbour, ho] at e
    rw [e, placedStrand, Equiv.symm_apply_apply]

/-- Across a truncation triangle. -/
theorem neighbour_corner (O : OctahedralData D T z) (t : T.Tet) {m i : Fin 4} (hm : m = 0 ∨ m = 1)
    (hi : (univ.erase m).image (row (O.diag (O.octa t).1) (O.octa t).2) = strandsAt i)
    {b : Fin 4} (hb : b ≠ m) {c : Fin 4} (hc : c ≠ i)
    (hbc : row (O.diag (O.octa t).1) (O.octa t).2 b = strandBetween i c) :
    row (O.diag (O.octa (T.neighbourSide t (O.place t m)).1).1)
        (O.octa (T.neighbourSide t (O.place t m)).1).2 (O.placeMap t m b) =
      strandBetween (D.partner ((O.octa t).1.1, i)).2 (D.gluing ((O.octa t).1.1, i) c) :=
  (O.corner t m i hm hi).2 (O.place t b) ((O.place t).injective.ne hb) c hc
    (by rw [placedStrand, Equiv.symm_apply_apply, hbc])

/-- Across a hexagon. -/
theorem neighbour_hexagon (O : OctahedralData D T z) (t : T.Tet) {m : Fin 4} (hm : m = 0 ∨ m = 1)
    (hs : ∀ i, (univ.erase m).image (row (O.diag (O.octa t).1) (O.octa t).2) ≠ strandsAt i)
    {b : Fin 4} (hb : b ≠ m) : row (O.diag (O.octa (T.neighbourSide t (O.place t m)).1).1)
        (O.octa (T.neighbourSide t (O.place t m)).1).2 (O.placeMap t m b) =
      row (O.diag (O.octa t).1) (O.octa t).2 b :=
  ((O.hexagon t m hm hs).2 (O.place t b) ((O.place t).injective.ne hb)).trans
    (by rw [placedStrand, Equiv.symm_apply_apply])

/-- What lies across a side is determined by the diagonals. -/
theorem octa_neighbour_eq (O : OctahedralData D T z) (O' : OctahedralData D T' z')
    (h : O.diag = O'.diag) {t : T.Tet} {t' : T'.Tet} (ht : O.octa t = O'.octa t') (m : Fin 4) :
    O.octa (T.neighbourSide t (O.place t m)).1 = O'.octa (T'.neighbourSide t' (O'.place t' m)).1 ∧
      O.placeMap t m = O'.placeMap t' m := by
  by_cases hm : m = 0 ∨ m = 1
  · have hrow : row (O'.diag (O'.octa t').1) (O'.octa t').2 =
        row (O.diag (O.octa t).1) (O.octa t).2 := by rw [h, ht]
    have key (ho : (O.octa (T.neighbourSide t (O.place t m)).1).1 =
          (O'.octa (T'.neighbourSide t' (O'.place t' m)).1).1) (f : Fin 4 → Fin 6)
        (hf : ∀ b, b ≠ m → row (O.diag (O.octa (T.neighbourSide t (O.place t m)).1).1)
          (O.octa (T.neighbourSide t (O.place t m)).1).2 (O.placeMap t m b) = f b)
        (hf' : ∀ b, b ≠ m → row (O'.diag (O'.octa (T'.neighbourSide t' (O'.place t' m)).1).1)
          (O'.octa (T'.neighbourSide t' (O'.place t' m)).1).2 (O'.placeMap t' m b) = f b)
        (F : Finset (Fin 6)) (hF : ∀ b, b ≠ m → f b ∈ F) (h3 : ∀ x ∈ F, x + 3 ∉ F) :
        O.octa (T.neighbourSide t (O.place t m)).1 =
            O'.octa (T'.neighbourSide t' (O'.place t' m)).1 ∧
          O.placeMap t m = O'.placeMap t' m := by
      rw [← h, ← ho] at hf'
      have := outer_unique (fun b hb => (hf b hb).trans (hf' b hb).symm)
        (fun b hb => (hf b hb).symm ▸ hF b hb) h3
      exact ⟨Prod.ext ho this.1, this.2⟩
    by_cases hs : ∃ i, (univ.erase m).image (row (O.diag (O.octa t).1) (O.octa t).2) = strandsAt i
    · obtain ⟨i, hi⟩ := hs
      have hi' := hrow ▸ hi
      have hc (b : Fin 4) (hb : b ≠ m) : ∃ c, c ≠ i ∧
          row (O.diag (O.octa t).1) (O.octa t).2 b = strandBetween i c := by
        obtain ⟨c, hc, e⟩ := mem_image.1 (hi ▸ mem_image_of_mem _ (mem_erase.2 ⟨hb, mem_univ b⟩))
        exact ⟨c, (mem_erase.1 hc).1, e.symm⟩
      choose! c hci hc using hc
      refine key (by rw [(O.corner t m i hm hi).1, (O'.corner t' m i hm hi').1, ht]) _
        (fun b hb => O.neighbour_corner t hm hi hb (hci b hb) (hc b hb)) (fun b hb => ?_) _
        (fun b hb => ?_) (add_three_notMem (D.partner ((O.octa t).1.1, i)).2)
      · rw [O'.neighbour_corner t' hm hi' hb (hci b hb) (hrow ▸ hc b hb), ht]
      · refine mem_image_of_mem _ (mem_erase.2 ⟨fun e => hci b hb ?_, mem_univ _⟩)
        rw [← D.gluing_apply] at e
        exact (D.gluing _).injective e
    · push Not at hs
      have hs' := hrow ▸ hs
      refine key (by rw [(O.hexagon t m hm hs).1, (O'.hexagon t' m hm hs').1, ht]) _
        (fun b hb => O.neighbour_hexagon t hm hs hb) (fun b hb => ?_) _
        (fun b hb => mem_image_of_mem _ (mem_erase.2 ⟨hb, mem_univ b⟩))
        (add_three_notMem_side _ _ m hm)
      rw [O'.neighbour_hexagon t' hm hs' hb, hrow]
  · rw [not_or] at hm
    rw [(O.neighbour_inner t hm.1 hm.2).1, (O.neighbour_inner t hm.1 hm.2).2,
      (O'.neighbour_inner t' hm.1 hm.2).1, (O'.neighbour_inner t' hm.1 hm.2).2, ht]
    exact ⟨rfl, rfl⟩

/-- **The diagonals determine the splitting**: two octahedral splittings of the complement of one
link with the same diagonals are isomorphic triangulations. -/
theorem nonempty_triangulationIso (O : OctahedralData D T z) (O' : OctahedralData D T' z')
    (h : O.diag = O'.diag) : Nonempty (TriangulationIso T T') := by
  let e : T.Tet ≃ T'.Tet := O.octa.trans O'.octa.symm
  have he (t : T.Tet) : O.octa t = O'.octa (e t) := (O'.octa.apply_symm_apply _).symm
  have hu (t : T.Tet) (m : Fin 4) : e (T.neighbourSide t (O.place t m)).1 =
      (T'.neighbourSide (e t) (O'.place (e t) m)).1 :=
    (Equiv.symm_apply_eq _).2 (O.octa_neighbour_eq O' h (he t) m).1
  have hv (t : T.Tet) (m : Fin 4) :
      (O'.place (e t) * (O.place t)⁻¹) (O.place t m) = O'.place (e t) m := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  have hg (t : T.Tet) (m : Fin 4) : T'.gluingPerm (e t) (O'.place (e t) m) =
      O'.place (e (T.neighbourSide t (O.place t m)).1) *
        (O.place (T.neighbourSide t (O.place t m)).1)⁻¹ * T.gluingPerm t (O.place t m) *
          (O'.place (e t) * (O.place t)⁻¹)⁻¹ := by
    have := (O.octa_neighbour_eq O' h (he t) m).2
    rw [placeMap, placeMap, ← hu] at this
    calc _ = O'.place (e (T.neighbourSide t (O.place t m)).1) *
          ((O'.place (e (T.neighbourSide t (O.place t m)).1))⁻¹ *
            T'.gluingPerm (e t) (O'.place (e t) m) * O'.place (e t)) * (O'.place (e t))⁻¹ := by
          group
      _ = _ := by
          rw [← this]
          group
  refine ⟨⟨e, fun t => O'.place (e t) * (O.place t)⁻¹, fun t a =>
    iff_of_true (O'.oriented.1 _ _) (O.oriented.1 _ _), ?_, ?_⟩⟩ <;> rintro ⟨t, a⟩ <;>
    obtain ⟨m, rfl⟩ := (O.place t).surjective a
  · refine Prod.ext ?_ ?_
    · exact (congrArg (fun a => (T'.neighbourSide (e t) a).1) (hv t m)).trans (hu t m).symm
    · refine (congrArg (fun a => (T'.neighbourSide (e t) a).2) (hv t m)).trans ?_
      rw [← T'.gluingPerm_apply_self, hg, Equiv.Perm.mul_apply,
        Equiv.Perm.inv_eq_iff_eq.2 (hv t m).symm, Equiv.Perm.mul_apply, T.gluingPerm_apply_self]
      rfl
  · exact (congrArg (T'.gluingPerm (e t)) (hv t m)).trans (hg t m)

end SpineCalculus.OctahedralData

end
