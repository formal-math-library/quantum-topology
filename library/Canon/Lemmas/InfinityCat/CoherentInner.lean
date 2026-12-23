import Canon.Lemmas.InfinityCat.CoherentExtension

/-!
# Extending a diagram from an inner horn

A partial coherent diagram indexed by a linear order with least element `z` and greatest
element `t`, defined on the chains of paths that avoid some element other than a fixed element
`k` strictly between `z` and `t`, extends to a coherent diagram when the mapping object from
`obj z` to `obj t` is a Kan complex: only the values on the chains from `z` to `t` that pass
through all elements but `k` are missing, and they are obtained by filling a box.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable {J : Type v} [LinearOrder J]

namespace HornDiagram

variable {k : J} {obj : J → C} (P : HornDiagram k obj)

/-- The partial diagram extends to a map on all chains of paths from the least element `z` to
the greatest element `t`, when the mapping object is a Kan complex: the map has the values of
the partial diagram on the chains that avoid some element other than `k`, and it is compatible
with composition at the elements strictly between `z` and `t`. -/
theorem exists_innerMap {z t : J} (hz : ∀ x, z ≤ x) (hzk : z < k) (hkt : k < t)
    (ht : ∀ x, x ≤ t) [SSet.KanComplex (sHom (obj z) (obj t))] :
    ∃ φ : Chains z t ⟶ sHom (obj z) (obj t),
      (∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (c : J) (hc : c ≠ k)
        (h : s ∈ (Chains.avoid c z t).obj d), φ.app d s = P.app z t d s c hc h) ∧
      ∀ (d : SimplexCategoryᵒᵖ) (e : J) (hze : z < e) (het : e < t) (s : (Chains z e).obj d)
        (u : (Chains e t).obj d), φ.app d (Chains.comp s u) =
          sComp (P.app z e d s t hkt.ne' (Chains.mem_avoid_of_lt het _))
            (P.app e t d u z hzk.ne (Chains.mem_avoid_of_gt hze _)) := by
  obtain ⟨φ, hφ₁, hφ₂⟩ := P.exists_map_of_box hzk.ne hkt.ne' le_rfl (Chains.innerBox z k t)
    (fun d s hs => hs.imp (fun ⟨c, _, _, hc, h⟩ => ⟨c, hc, h⟩) id)
    (fun g => Chains.exists_extension_of_innerBox hzk hkt g)
  refine ⟨φ, fun d s c hc h => ?_, fun d e hze het s u => hφ₂ d e hze het s u
    (Or.inr ⟨e, hze, het, Chains.comp_mem_through s u⟩)⟩
  have hcz : c ≠ z := fun hcz => h 0 (hcz ▸ (s.obj 0).left)
  have hct : c ≠ t := fun hct => h 0 (hct ▸ (s.obj 0).right)
  exact hφ₁ d s c hc h
    (Or.inl ⟨c, lt_of_le_of_ne (hz c) hcz.symm, lt_of_le_of_ne (ht c) hct, hc, h⟩)

/-- A family of maps on all chains of paths, given by the partial diagram on the chains from
`a` to `b` for `b ≠ t` or `z < a`, and by a given map on the chains from `z` to `t`. -/
theorem exists_app_of_inner {z t : J} (hz : ∀ x, z ≤ x) (hzk : z < k) (hkt : k < t)
    (ht : ∀ x, x ≤ t)
    (φ : ∀ d : SimplexCategoryᵒᵖ, (Chains z t).obj d → (sHom (obj z) (obj t)).obj d) :
    ∃ A : ∀ (a b : J) (d : SimplexCategoryᵒᵖ),
        (Chains a b).obj d → (sHom (obj a) (obj b)).obj d,
      (∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d), A z t d s = φ d s) ∧
      (∀ (a b : J) (hb : b ≠ t) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d),
        A a b d s = P.app a b d s t hkt.ne'
          (Chains.mem_avoid_of_lt (lt_of_le_of_ne (ht b) hb) s)) ∧
      ∀ (a : J) (ha : z < a) (d : SimplexCategoryᵒᵖ) (s : (Chains a t).obj d),
        A a t d s = P.app a t d s z hzk.ne (Chains.mem_avoid_of_gt ha s) := by
  classical
  refine ⟨fun a b d s => if hb : b = t then
      (if ha : a = z then by subst ha hb; exact φ d s
      else P.app a b d s z hzk.ne (Chains.mem_avoid_of_gt
        (lt_of_le_of_ne (hz a) (Ne.symm ha)) s))
    else P.app a b d s t hkt.ne'
      (Chains.mem_avoid_of_lt (lt_of_le_of_ne (ht b) hb) s), ?_, ?_, ?_⟩
  · intro d s
    change dite _ _ _ = _
    rw [dif_pos rfl, dif_pos rfl]
  · intro a b hb d s
    change dite _ _ _ = _
    rw [dif_neg hb]
  · intro a ha d s
    change dite _ _ _ = _
    rw [dif_pos rfl, dif_neg ha.ne']

/-- Let `J` be a linear order with least element `z` and greatest element `t`, and let `k` be
strictly between them.  A partial coherent diagram on the chains of paths that avoid some
element other than `k` extends to a coherent diagram, as soon as a map on the chains from `z` to
`t` has its values and is compatible with composition at the elements strictly between them; it
can be taken with the values of this map on these chains. -/
theorem exists_diagram_of_innerMap {z t : J} (hz : ∀ x, z ≤ x) (hzk : z < k) (hkt : k < t)
    (ht : ∀ x, x ≤ t) (φ : Chains z t ⟶ sHom (obj z) (obj t))
    (hφa : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (c : J) (hc : c ≠ k)
      (h : s ∈ (Chains.avoid c z t).obj d), φ.app d s = P.app z t d s c hc h)
    (hφc : ∀ (d : SimplexCategoryᵒᵖ) (e : J) (hze : z < e) (het : e < t)
      (s : (Chains z e).obj d) (u : (Chains e t).obj d), φ.app d (Chains.comp s u) =
        sComp (P.app z e d s t hkt.ne' (Chains.mem_avoid_of_lt het _))
          (P.app e t d u z hzk.ne (Chains.mem_avoid_of_gt hze _))) :
    ∃ F : Diagram obj, F.Extends P ∧
      ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d), F.app z t d s = φ.app d s := by
  have htk : t ≠ k := hkt.ne'
  have hzk' : z ≠ k := hzk.ne
  obtain ⟨A, hA₁, hA₂, hA₃⟩ := P.exists_app_of_inner hz hzk hkt ht (fun d => φ.app d)
  have hcase : ∀ a b : J, b ≠ t ∨ (t = b ∧ (z = a ∨ z < a)) := by
    intro a b
    by_cases hb : b = t
    · exact Or.inr ⟨hb.symm, eq_or_lt_of_le (hz a)⟩
    · exact Or.inl hb
  have hmap : ∀ (a b : J) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (s : (Chains a b).obj d),
      A a b d' ((Chains a b).map θ s) = (sHom (obj a) (obj b)).map θ (A a b d s) := by
    intro a b d d' θ s
    rcases hcase a b with hb | ⟨rfl, rfl | ha⟩
    · rw [hA₂ a b hb, hA₂ a b hb]
      exact P.app_map a b θ s t htk _
    · rw [hA₁, hA₁]
      exact NatTrans.naturality_apply φ θ s
    · rw [hA₃ a ha, hA₃ a ha]
      exact P.app_map a _ θ s z hzk' _
  have hid : ∀ (a : J) (d : SimplexCategoryᵒᵖ), A a a d (Chains.id a d) = sId (obj a) d := by
    intro a d
    by_cases ha : a = t
    · obtain rfl : t = a := ha.symm
      rw [hA₃ t (hzk.trans hkt)]
      exact P.app_id t d z hzk' _
    · rw [hA₂ a a ha]
      exact P.app_id a d t htk _
  have hcomp : ∀ (a e b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a e).obj d)
      (u : (Chains e b).obj d),
      A a b d (Chains.comp s u) = sComp (A a e d s) (A e b d u) := by
    intro a e b d s u
    have hae : a ≤ e := Chains.le_of_chain s
    have heb : e ≤ b := Chains.le_of_chain u
    by_cases hb : b = t
    swap
    · have he : e ≠ t := fun h => hb (le_antisymm (ht b) (h ▸ heb))
      rw [hA₂ a b hb, hA₂ a e he, hA₂ e b hb]
      exact P.app_comp a e b d s u t htk _ _ _
    obtain rfl : t = b := hb.symm
    by_cases he : e = t
    · obtain rfl : t = e := he.symm
      obtain rfl := Chains.eq_id u
      rw [Chains.comp_id, hid, sComp_id]
    have het : e < t := lt_of_le_of_ne (ht e) he
    rcases eq_or_lt_of_le (hz a) with rfl | ha
    · rcases eq_or_lt_of_le (hz e) with rfl | hze
      · obtain rfl := Chains.eq_id s
        rw [Chains.id_comp, hid, sId_comp]
      · rw [hA₁, hA₂ z e he, hA₃ e hze]
        exact hφc d e hze het s u
    · have hze : z < e := ha.trans_le hae
      rw [hA₃ a ha, hA₂ a e he, hA₃ e hze]
      exact P.app_comp' s u z t z hzk' htk hzk' _ _ _
  have hext : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d) (c : J)
      (hc : c ≠ k) (h : s ∈ (Chains.avoid c a b).obj d), A a b d s = P.app a b d s c hc h := by
    intro a b d s c hc h
    rcases hcase a b with hb | ⟨rfl, rfl | ha⟩
    · rw [hA₂ a b hb]
      exact P.app_congr a b d s t c htk hc _ h
    · rw [hA₁]
      exact hφa d s c hc h
    · rw [hA₃ a ha]
      exact P.app_congr a t d s z c hzk' hc _ h
  exact ⟨⟨A, hmap, hid, hcomp⟩, hext, hA₁⟩

/-- Let `J` be a linear order with least element `z` and greatest element `t`, and let `k` be
strictly between them.  A partial coherent diagram on the chains of paths that avoid some
element other than `k` extends to a coherent diagram, provided that the mapping object from
`obj z` to `obj t` is a Kan complex. -/
theorem exists_diagram_of_inner {z t : J} (hz : ∀ x, z ≤ x) (hzk : z < k) (hkt : k < t)
    (ht : ∀ x, x ≤ t) [SSet.KanComplex (sHom (obj z) (obj t))] :
    ∃ F : Diagram obj, F.Extends P :=
  let ⟨φ, hφa, hφc⟩ := P.exists_innerMap hz hzk hkt ht
  (P.exists_diagram_of_innerMap hz hzk hkt ht φ hφa hφc).imp fun _ h => h.1

end HornDiagram

end CoherentNerve
