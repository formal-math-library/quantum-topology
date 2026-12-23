/-
The dimension of the collapsed directions.
-/
import Canon.Lemmas.Jacobi.Strands.Collision.Directions

/-!
# Counting collapsed directions

Where the slope system is not singular, a cluster without legs has three edges leaving it.  So a
collapsed direction that keeps the parameter is determined by one number at each half-edge that
leaves a cluster, and the cluster of the root needs none: the bound is strict.  If the bound for
all collapsed directions is attained, some vertex has exactly two collapsed edges.

## Main results

* `Jacobi.Strands.three_le_of_no_leg`
* `Jacobi.Strands.finrank_collapsed_parameter_lt`
* `Jacobi.Strands.exists_two_of_balanced`

This file contains lemmas and auxiliary definitions only.
-/

open Module

noncomputable section

namespace Jacobi.Strands

variable {t s n : ℕ} {p v : Feet n} {col : Fin s → Fin n} {root : Fin s}
  {D : Diagram (Fin t) (Fin s)} {Z : Finset (HalfEdge (Fin t) (Fin s))}

/-- The velocity of a trivalent vertex is its coordinate. -/
theorem pointVelocity_inl (a : Fin t) (i : Fin 3) (x : Coord t s) :
    pointVelocity v col root (Sum.inl a) i x = x (Sum.inl (a, i)) := by
  simp [pointVelocity, pointMap, coordinate]

/-- The horizontal velocities of a leg are those of its line times that of the parameter. -/
theorem pointVelocity_inr_castSucc (l : Fin s) (i : Fin 2) (x : Coord t s) :
    pointVelocity v col root (Sum.inr l) i.castSucc x = v (col l) i * x (Sum.inr root) := by
  fin_cases i <;> simp [pointVelocity, pointMap, coordinate]

/-- The vertical velocity of a leg is its coordinate, and zero at the root. -/
theorem pointVelocity_inr_two (l : Fin s) (x : Coord t s) :
    pointVelocity v col root (Sum.inr l) 2 x = if l = root then 0 else x (Sum.inr l) := by
  by_cases hl : l = root <;> simp [pointVelocity, pointMap, height, coordinate, hl]

open Classical in
/-- The half-edges outside `Z` at the cluster of a vertex. -/
def leaving (D : Diagram (Fin t) (Fin s)) (Z : Finset (HalfEdge (Fin t) (Fin s)))
    (w : Fin t ⊕ Fin s) : Finset (HalfEdge (Fin t) (Fin s)) :=
  Finset.univ.filter fun h => h ∉ Z ∧ Clustered D Z w (Diagram.vertexOf h)

/-- A leaving half-edge is outside `Z` and at the cluster. -/
theorem mem_leaving {w : Fin t ⊕ Fin s} {h : HalfEdge (Fin t) (Fin s)} :
    h ∈ leaving D Z w ↔ h ∉ Z ∧ Clustered D Z w (Diagram.vertexOf h) := by
  simp [leaving]

/-- Clustered vertices have the same leaving half-edges. -/
theorem leaving_eq {a b : Fin t ⊕ Fin s} (hab : Clustered D Z a b) :
    leaving D Z a = leaving D Z b := by
  ext h
  simp only [mem_leaving]
  exact and_congr_right fun _ =>
    ⟨fun k => (Relation.EqvGen.symm _ _ hab).trans _ _ _ k, fun k => hab.trans _ _ _ k⟩

/-- If not all edges are collapsed, some edge leaves the cluster of each vertex. -/
theorem leaving_nonempty (hconn : ∀ a b, D.Linked a b) (hne : Z ≠ Finset.univ)
    (w : Fin t ⊕ Fin s) : (leaving D Z w).Nonempty := by
  by_contra hK
  have hin : ∀ h, Clustered D Z w (Diagram.vertexOf h) → h ∈ Z := fun h hh => by
    by_contra hn
    exact hK ⟨h, mem_leaving.2 ⟨hn, hh⟩⟩
  have hall : ∀ b, Clustered D Z w b := fun b => by
    induction hconn w b with
    | refl => exact Relation.EqvGen.refl w
    | tail _ hbc ih =>
      obtain ⟨h, hb, hc⟩ := hbc
      exact ih.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨h, hin h (hb.symm ▸ ih), hb, hc⟩)
  exact hne (Finset.eq_univ_iff_forall.2 fun h => hin h (hall _))

/-- Clustered vertices are clustered by the edges at the cluster. -/
theorem clustered_pair {w : Fin t ⊕ Fin s} {h : HalfEdge (Fin t) (Fin s)} (hh : h ∈ Z)
    (hw : Clustered D Z w (Diagram.vertexOf h)) :
    Clustered D Z w (Diagram.vertexOf (D.pair h)) :=
  hw.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨h, hh, rfl, rfl⟩)

/-- Where the system is not singular, at least three edges leave a cluster without legs. -/
theorem three_le_of_no_leg (hZ : ∀ h ∈ Z, D.pair h ∈ Z) {u : Coord t s}
    (hu : ((system p v col root D).matrix u).det ≠ 0) {w : Fin t ⊕ Fin s}
    (hw : ∀ l, ¬Clustered D Z w (Sum.inr l)) : 3 ≤ (leaving D Z w).card := by
  classical
  set C : Finset (HalfEdge (Fin t) (Fin s)) :=
    Finset.univ.filter fun h => Clustered D Z w (Diagram.vertexOf h) with hCdef
  have hC : ∀ h, h ∈ C ↔ Clustered D Z w (Diagram.vertexOf h) := fun h => by simp [hCdef]
  set Z' := Z ∩ C with hZ'def
  have hZ' : ∀ h ∈ Z', D.pair h ∈ Z' := fun h hh => by
    rw [hZ'def, Finset.mem_inter, hC] at hh ⊢
    exact ⟨hZ h hh.1, clustered_pair hh.1 hh.2⟩
  set e : (({h // h ∉ C} → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] Coord t s :=
    { toFun := fun q h => if hh : h ∈ C then
        Sum.elim (fun a => q.2 a.2) (fun _ => 0) h else q.1 ⟨h, hh⟩
      map_add' := fun q r => funext fun h => by
        by_cases hh : h ∈ C
        · rcases h with a | l <;> simp [hh]
        · simp [hh]
      map_smul' := fun c q => funext fun h => by
        by_cases hh : h ∈ C
        · rcases h with a | l <;> simp [hh]
        · simp [hh] } with hedef
  obtain ⟨a₀, hw₀⟩ : ∃ a, w = Sum.inl a := by
    rcases w with a | l
    · exact ⟨a, rfl⟩
    · exact absurd (Relation.EqvGen.refl _) (hw l)
  have hinj : Function.Injective e := by
    rintro ⟨f, g⟩ ⟨f', g'⟩ hq
    have h₀ : ∀ i, (Sum.inl (a₀, i) : HalfEdge (Fin t) (Fin s)) ∈ C := fun i =>
      (hC _).2 (hw₀ ▸ Relation.EqvGen.refl _)
    refine Prod.ext (funext fun h => ?_) (funext fun i => ?_)
    · simpa [hedef, h.2] using congrFun hq h
    · simpa [hedef, h₀ i] using congrFun hq (Sum.inl (a₀, i))
  have hle : LinearMap.range e ≤ collapsed v col root D Z' := by
    rintro _ ⟨q, rfl⟩ h hh i
    have hh' := hZ' h hh
    rw [hZ'def, Finset.mem_inter, hC] at hh hh'
    have hp : ∀ x, Clustered D Z w x → pointVelocity v col root x i (e q) = q.2 i := by
      rintro (a | l) hx
      · rw [pointVelocity_inl]
        have hm : (Sum.inl (a, i) : HalfEdge (Fin t) (Fin s)) ∈ C := (hC _).2 hx
        simp [hedef, hm]
      · exact absurd hx (hw l)
    rw [hp _ hh'.2, hp _ hh.2]
  have h1 := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, finrank_fintype_fun_eq_card,
    finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_coe,
    Fintype.card_fin] at h1
  have h2 : finrank ℝ (collapsed v col root D Z') + Z'.card ≤ _ :=
    (system p v col root D).finrank_add_card_le Z' hu _ (collapsed_system p hZ')
  have hsplit : (leaving D Z w).card + Z'.card = C.card := by
    have hl : leaving D Z w = C \ Z := by
      ext h
      rw [mem_leaving, Finset.mem_sdiff, hC, and_comm]
    rw [hl, hZ'def, Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter C Z
  have := C.card_le_univ
  omega

/-- **The strict bound.**  Where the system is not singular and not all edges are collapsed, the
collapsed directions that keep the parameter have fewer dimensions than there are equations
outside `Z`. -/
theorem finrank_collapsed_parameter_lt (hZ : ∀ h ∈ Z, D.pair h ∈ Z)
    (hconn : ∀ a b, D.Linked a b) (hne : Z ≠ Finset.univ) {u : Coord t s}
    (hu : ((system p v col root D).matrix u).det ≠ 0) :
    finrank ℝ ↥(collapsed v col root D Z ⊓
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : HalfEdge (Fin t) (Fin s) => ℝ)
        (Sum.inr root))) + Z.card < Fintype.card (HalfEdge (Fin t) (Fin s)) := by
  classical
  set K : Submodule ℝ (Coord t s) := collapsed v col root D Z ⊓
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : HalfEdge (Fin t) (Fin s) => ℝ)
        (Sum.inr root)) with hKdef
  have hK : ∀ x ∈ K, x ∈ collapsed v col root D Z ∧ x (Sum.inr root) = 0 := fun x hx => by
    rw [hKdef, Submodule.mem_inf, LinearMap.mem_ker] at hx
    exact hx
  let : BEq (HalfEdge (Fin t) (Fin s)) := instBEqOfDecidableEq
  set c : HalfEdge (Fin t) (Fin s) → Fin 3 := fun h =>
    ⟨2 - (leaving D Z (Diagram.vertexOf h)).toList.idxOf h, by omega⟩ with hcdef
  have hc : ∀ w (i : Fin 3), 2 - (i : ℕ) < (leaving D Z w).card →
      ∃ h, h ∉ Z ∧ Clustered D Z w (Diagram.vertexOf h) ∧ c h = i := by
    intro w i hlt
    rw [← Finset.length_toList] at hlt
    have hm : (leaving D Z w).toList[2 - (i : ℕ)] ∈ leaving D Z w :=
      Finset.mem_toList.1 (List.getElem_mem hlt)
    obtain ⟨hn, hcl⟩ := mem_leaving.1 hm
    refine ⟨_, hn, hcl, Fin.ext ?_⟩
    simp only [hcdef, ← leaving_eq hcl]
    rw [List.Nodup.idxOf_getElem (Finset.nodup_toList _)]
    omega
  set Φ : K →ₗ[ℝ] ({h // h ∉ Z} → ℝ) :=
    LinearMap.pi fun h => (pointVelocity v col root (Diagram.vertexOf h.1) (c h.1)).comp K.subtype
      with hΦ
  have hΦ' : ∀ (x : K) h, Φ x h = pointVelocity v col root (Diagram.vertexOf h.1) (c h.1) x :=
    fun _ _ => rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot]
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    rw [LinearMap.mem_ker] at hx
    have hzero : ∀ w i, pointVelocity v col root w i (x : Coord t s) = 0 := by
      intro w i
      by_cases hlt : 2 - (i : ℕ) < (leaving D Z w).card
      · obtain ⟨h, hn, hcl, hi⟩ := hc w i hlt
        have := congrFun hx ⟨h, hn⟩
        rw [hΦ', hi, ← pointVelocity_eq_of_clustered (hK _ x.2).1 hcl] at this
        exact this
      · obtain ⟨l, hl⟩ : ∃ l, Clustered D Z w (Sum.inr l) := by
          by_contra hno
          push Not at hno
          have := three_le_of_no_leg hZ hu hno
          omega
        have := (leaving_nonempty hconn hne w).card_pos
        obtain ⟨i, rfl⟩ : ∃ j : Fin 2, i = j.castSucc :=
          ⟨⟨i, by omega⟩, Fin.ext rfl⟩
        rw [pointVelocity_eq_of_clustered (hK _ x.2).1 hl, pointVelocity_inr_castSucc,
          (hK _ x.2).2, mul_zero]
    refine Subtype.ext (funext fun h => ?_)
    rcases h with ⟨a, i⟩ | l
    · simpa [pointVelocity_inl] using hzero (Sum.inl a) i
    · by_cases hl : l = root
      · exact hl ▸ (hK _ x.2).2
      · simpa [pointVelocity_inr_two, hl] using hzero (Sum.inr l) 2
  obtain ⟨h₀, hn₀, hcl₀, hc₀⟩ := hc (Sum.inr root) 2
    (by simpa using (leaving_nonempty hconn hne (Sum.inr root)).card_pos)
  have hsurj : ¬Function.Surjective Φ := fun hs => by
    obtain ⟨x, hx⟩ := hs fun _ => 1
    have := congrFun hx ⟨h₀, hn₀⟩
    rw [hΦ', hc₀, ← pointVelocity_eq_of_clustered (hK _ x.2).1 hcl₀, pointVelocity_inr_two,
      if_pos rfl] at this
    exact zero_ne_one this
  have h1 := LinearMap.finrank_range_of_inj hinj
  have h2 : finrank ℝ (LinearMap.range Φ) < finrank ℝ ({h // h ∉ Z} → ℝ) :=
    Submodule.finrank_lt fun e => hsurj (LinearMap.range_eq_top.1 e)
  rw [h1, finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_coe] at h2
  omega

/-- If the collapsed directions have the largest dimension, some vertex has exactly two collapsed
edges, unless all are collapsed. -/
theorem exists_two_of_balanced (hD : D.IsLoopFree) (hZ : ∀ h ∈ Z, D.pair h ∈ Z)
    (hconn : ∀ a b, D.Linked a b) (hne : Z ≠ Finset.univ) (hempty : Z.Nonempty) {u : Coord t s}
    (hu : ((system p v col root D).matrix u).det ≠ 0)
    (hdim : finrank ℝ (collapsed v col root D Z) + Z.card =
      Fintype.card (HalfEdge (Fin t) (Fin s))) :
    ∃ (a : Fin t) (i : Fin 3), Sum.inl (a, i) ∉ Z ∧ ∀ j, j ≠ i → Sum.inl (a, j) ∈ Z := by
  classical
  obtain ⟨h, hh⟩ := hempty
  obtain ⟨g, hg⟩ := leaving_nonempty hconn hne (Diagram.vertexOf h)
  -- a vertex of a cluster with edges both inside and outside
  have key : ∀ a b, Clustered D Z a b →
      ((∃ k ∈ Z, Diagram.vertexOf k = a) ↔ ∃ k ∈ Z, Diagram.vertexOf k = b) := by
    intro a b hab
    induction hab with
    | rel a b k =>
      obtain ⟨k, hk, rfl, rfl⟩ := k
      exact ⟨fun _ => ⟨_, hZ k hk, rfl⟩, fun _ => ⟨k, hk, rfl⟩⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨hgZ, hgc⟩ := mem_leaving.1 hg
  obtain ⟨k, hk, hkg⟩ := (key _ _ hgc).1 ⟨h, hh, rfl⟩
  obtain ⟨⟨a, i⟩, rfl⟩ : ∃ q, g = Sum.inl q := by
    rcases g with q | l
    · exact ⟨q, rfl⟩
    · rcases k with q | l'
      · simp [Diagram.vertexOf] at hkg
      · simp only [Diagram.vertexOf, Sum.inr.injEq] at hkg
        exact absurd (hkg ▸ hk) hgZ
  by_contra hno
  push Not at hno
  obtain ⟨j, hji, hj⟩ := hno a i hgZ
  obtain ⟨⟨a', m⟩, rfl⟩ : ∃ q, k = Sum.inl q := by
    rcases k with q | l'
    · exact ⟨q, rfl⟩
    · simp [Diagram.vertexOf] at hkg
  simp only [Diagram.vertexOf, Sum.inl.injEq] at hkg
  subst a'
  -- the only collapsed edge at `a` is that of the slot `m`
  have honly : ∀ r, r ≠ m → (Sum.inl (a, r) : HalfEdge (Fin t) (Fin s)) ∉ Z := by
    intro r hr
    have hmi : m ≠ i := fun e => hgZ (e ▸ hk)
    have hmj : m ≠ j := fun e => hj (e ▸ hk)
    have : r = i ∨ r = j := by omega
    rcases this with rfl | rfl
    · exact hgZ
    · exact hj
  set k₀ : HalfEdge (Fin t) (Fin s) := Sum.inl (a, m)
  set Z' := (Z.erase k₀).erase (D.pair k₀) with hZ'def
  have hother : ∀ h ∈ Z', Diagram.vertexOf h ≠ Sum.inl a := by
    intro h hh e
    simp only [hZ'def, Finset.mem_erase] at hh
    rcases h with ⟨a', r⟩ | l
    · simp only [Diagram.vertexOf, Sum.inl.injEq] at e
      subst a'
      exact honly r (fun e => hh.2.1 (by rw [e])) hh.2.2
    · simp [Diagram.vertexOf] at e
  have hZ' : ∀ h ∈ Z', D.pair h ∈ Z' := fun h hh => by
    simp only [hZ'def, Finset.mem_erase] at hh ⊢
    refine ⟨fun e => hh.2.1 (D.pair_injective e), fun e => hh.1 ?_, hZ h hh.2.2⟩
    rw [← e, D.pair_pair]
  set E : (Fin 3 → ℝ) →ₗ[ℝ] Coord t s :=
    { toFun := fun g => Sum.elim (fun q => if q.1 = a then g q.2 else 0) fun _ => 0
      map_add' := fun f g => funext fun h => by
        rcases h with q | l
        · by_cases hq : q.1 = a <;> simp [hq]
        · simp
      map_smul' := fun r f => funext fun h => by
        rcases h with q | l
        · by_cases hq : q.1 = a <;> simp [hq]
        · simp } with hEdef
  have hE : ∀ f, ∀ w ≠ Sum.inl a, ∀ r, pointVelocity v col root w r (E f) = 0 := by
    intro f w hw r
    rcases w with b | l
    · rw [pointVelocity_inl]
      have : b ≠ a := fun e => hw (by rw [e])
      simp [hEdef, this]
    · by_cases hl : l = root <;>
        fin_cases r <;> simp [pointVelocity, pointMap, height, coordinate, hEdef, hl]
  set Ψ : (collapsed v col root D Z × (Fin 3 → ℝ)) →ₗ[ℝ] Coord t s :=
    (collapsed v col root D Z).subtype.coprod E with hΨ
  have hle : LinearMap.range Ψ ≤ collapsed v col root D Z' := by
    rintro _ ⟨⟨x, f⟩, rfl⟩ h hh r
    have hx := x.2 h (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hh)) r
    simp only [hΨ, LinearMap.coprod_apply, Submodule.coe_subtype, map_add,
      hE f _ (hother h hh), hE f _ (hother _ (hZ' h hh)), hx]
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot]
    refine (Submodule.eq_bot_iff _).2 ?_
    rintro ⟨x, f⟩ hq
    have hsum : (x : Coord t s) + E f = 0 := hq
    have hv : Diagram.vertexOf k₀ = Sum.inl a := rfl
    have hne' : Diagram.vertexOf (D.pair k₀) ≠ Sum.inl a := hv ▸ hD k₀
    have hf : f = 0 := funext fun r => by
      have h1 := congrArg (pointVelocity v col root (Sum.inl a) r) hsum
      have h2 := congrArg (pointVelocity v col root (Diagram.vertexOf (D.pair k₀)) r) hsum
      rw [map_add, map_zero, hE f _ hne', add_zero] at h2
      have hx := x.2 k₀ hk r
      rw [hv, h2] at hx
      rw [map_add, map_zero, ← hx, zero_add, pointVelocity_inl] at h1
      simpa [hEdef] using h1
    subst hf
    rw [map_zero, add_zero] at hsum
    exact Prod.ext (Subtype.ext hsum) rfl
  have h1 := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, finrank_fintype_fun_eq_card,
    Fintype.card_fin] at h1
  have h2 : finrank ℝ (collapsed v col root D Z') + Z'.card ≤ _ :=
    (system p v col root D).finrank_add_card_le Z' hu _ (collapsed_system p hZ')
  have h3 : Z'.card + 2 = Z.card := by
    rw [hZ'def, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨D.pair_ne _, hZ _ hk⟩),
      Finset.card_erase_of_mem hk]
    have : 2 ≤ Z.card := by
      calc 2 = ({k₀, D.pair k₀} : Finset _).card := (Finset.card_pair (D.pair_ne k₀).symm).symm
        _ ≤ Z.card := Finset.card_le_card (by simp [Finset.insert_subset_iff, hk, hZ _ hk, k₀])
    omega
  omega

end Jacobi.Strands

end
