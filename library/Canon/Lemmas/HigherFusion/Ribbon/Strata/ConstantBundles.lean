import Canon.Lemmas.HigherFusion.Ribbon.Strata.Operators

/-!
# The bundle over the simplex of a chain of framed maps

Framed maps `f i j` of regions, for `i ≤ j`, that compose give a bundle over the simplex whose link
maps are these maps at all points of the simplex.

## Main definitions

* `HigherFusion.Region.SimplexBundle.ofMaps`: the bundle of a chain of framed maps.

## Main results

* `HigherFusion.Region.SimplexBundle.ofMaps_reindex`: the bundle is natural in the simplex.
-/

open Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube IsSmooth isSmooth_fst)

variable {P Q : ParameterSpace} {m n : ℕ}

section Maps

variable (D : Fin (n + 1) → Region P) (f : ∀ i j : Fin (n + 1), i ≤ j → Map (D j) (D i))

/-- The resolution of the bundle of a chain of framed maps: on every face that contains the point
the map to the stratum of this face is defined. -/
def mapsSet (j : Fin (n + 1)) : Set (P.prod (cube j)).Space :=
  {x | (x.1, x.2.1) ∈ (D j).space ∧ (∀ k, x.2.2 k ∈ Icc 0 1) ∧
    ∀ k : Fin j, x.2.2 k = 0 → (x.1, x.2.1) ∈ (f ⟨k, k.2.trans j.2⟩ j k.2.le).U}

variable {D f} (hid : ∀ i, f i i le_rfl = Map.id (D i))
  (hcomp : ∀ i j k (h : i ≤ j) (h' : j ≤ k), (f j k h').comp (f i j h) = f i k (h.trans h'))

include hid in
/-- On a face the map to the stratum of the face is defined. -/
theorem mem_of_mem_mapsSet {i j : Fin (n + 1)} (h : i ≤ j) {x : (P.prod (cube j)).Space}
    (hx : x ∈ mapsSet D f j) (hi : x.2.2 ∈ face i j) : (x.1, x.2.1) ∈ (f i j h).U := by
  rcases h.lt_or_eq with h' | rfl
  · exact hx.2.2 ⟨i, h'⟩ (hi.2 h')
  · rw [hid]
    exact hx.1

include hcomp in
/-- A point lies in the open part of a composite if and only if its image lies in that of the second
map. -/
theorem mem_trans_iff {i j k : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ k) {x : P.Space} :
    x ∈ (f i k (h.trans h')).U ↔ x ∈ (f j k h').U ∧ (f j k h').toTarget x ∈ (f i j h).U := by
  rw [← hcomp i j k h h']
  rfl

include hid hcomp in
/-- The link maps of the bundle of a chain of framed maps. -/
theorem isFramedMap_mapsSet {i j : Fin (n + 1)} (h : i ≤ j) : IsFramedMap
    (resolved (D j) {x | x.2.2 ∈ face i j})
    ((resolved (D i) (mapsSet D f i)).pull (Prod.map id (lower h)))
    (mapsSet D f j ∩ {x | x.2.2 ∈ face i j})
    ((mapsSet D f j ∩ {x | x.2.2 ∈ face i j}).indicator fun x => (f i j h).ψ (x.1, x.2.1))
    ((mapsSet D f j ∩ {x | x.2.2 ∈ face i j}).indicator fun x => (f i j h).frame (x.1, x.2.1)) := by
  choose O hO hUO using fun k : Fin i => (f ⟨k, k.2.trans i.2⟩ i k.2.le).isFramedMap.exists_isOpen
  let W : Set (P.prod (cube j)).Space :=
    ⋂ k : Fin i, {y | y.2.2 (k.castLE h) ≠ 0} ∪ {y | (y.1, y.2.1) ∈ O k}
  have hW : IsOpen W := isOpen_iInter_of_finite fun k =>
    (isOpen_ne_fun ((continuous_apply _).comp' (continuous_snd.comp' continuous_snd))
      continuous_const).union ((hO k).preimage
        (continuous_fst.prodMk (continuous_fst.comp' continuous_snd)))
  have hWU : ∀ (k : Fin i) (y : (P.prod (cube j)).Space), (y.1, y.2.1) ∈ (D i).space →
      ((y.1, y.2.1) ∈ O k ↔ (y.1, y.2.1) ∈ (f ⟨k, k.2.trans i.2⟩ i k.2.le).U) := fun k y hy =>
    ⟨fun hy' => (hUO k).ge ⟨hy', hy⟩, fun hy' => ((hUO k).le hy').1⟩
  refine (Map.isFramedMap_pull (P := P.prod (cube j)) (f i j h)
    (isSmooth_fst (Q := cube j))).restrictTo (S := {s | s.2 ∈ face i j})
      ((isClosed_face i j).preimage continuous_snd) hW
      (fun x => ⟨fun ⟨hx, hi⟩ => ?_, fun ⟨hi, hx, hxW⟩ =>
        ⟨⟨(f i j h).subset hx, hi.1, fun k hk0 => ?_⟩, hi⟩⟩) (fun x => and_comm) ?_ ?_
      rfl rfl rfl rfl
  · have hf := mem_of_mem_mapsSet hid h hx hi
    refine ⟨hi, hf, mem_iInter.2 fun k => ?_⟩
    by_cases hk : x.2.2 (k.castLE h) = 0
    · exact .inr ((hUO k).le ((mem_trans_iff hcomp k.2.le h).1
        (hx.2.2 (k.castLE h) hk)).2).1
    · exact .inl hk
  · rcases lt_trichotomy (⟨k, k.2.trans j.2⟩ : Fin (n + 1)) i with hki | rfl | hik
    · exact (mem_trans_iff hcomp hki.le h).2 ⟨hx, (hWU ⟨k, hki⟩ ((f i j h).ψ (x.1, x.2.1), x.2)
        ((f i j h).isFramedMap.mapsTo _ hx)).1
          ((mem_iInter.1 hxW ⟨k, hki⟩).resolve_left fun h => h hk0)⟩
    · exact hx
    · exact ((mem_trans_iff hcomp hik.le k.2.le).1 hx).1
  · refine fun y hy => ⟨hy.1, mem_iInter.2 fun k => ?_⟩
    by_cases hk : y.2.2 (k.castLE h) = 0
    · exact .inr ((hWU k y hy.1).2 (hy.2.2.2 k hk))
    · exact .inl hk
  · exact fun y hy hS => ⟨hy.1, hy.1, fun k => hS.1 _, fun k hk0 => (hWU k y hy.1).1
      ((mem_iInter.1 hy.2 k).resolve_left fun h => h hk0)⟩

variable (D f)

/-- The bundle over the simplex whose link maps are the framed maps of a chain at all points. -/
def SimplexBundle.ofMaps (hid : ∀ i, f i i le_rfl = Map.id (D i))
    (hcomp : ∀ i j k (h : i ≤ j) (h' : j ≤ k), (f j k h').comp (f i j h) = f i k (h.trans h')) :
    SimplexBundle P n where
  fibre := D
  U := mapsSet D f
  link i j h := (mapsSet D f j ∩ {x | x.2.2 ∈ face i j}).indicator fun x =>
    (f i j h).ψ (x.1, x.2.1)
  frame i j h := (mapsSet D f j ∩ {x | x.2.2 ∈ face i j}).indicator fun x =>
    (f i j h).frame (x.1, x.2.1)
  subset j x hx := ⟨hx.1, hx.2.1⟩
  generic j x hx hu := ⟨hx, fun k => Ioc_subset_Icc_self (hu k), fun k h0 =>
    absurd h0 (hu k).1.ne'⟩
  isFramedMap i j h := isFramedMap_mapsSet hid hcomp h
  refl j x hx := by
    have hx' : x ∈ mapsSet D f j ∩ {x | x.2.2 ∈ face j j} :=
      ⟨hx, hx.2.1, fun h => absurd h (lt_irrefl _)⟩
    simp only [indicator_of_mem hx', hid]
    exact ⟨Map.id_ψ hx.1, fun t => Map.id_frame hx.1 t⟩
  trans i j k h h' x hx hi hj := by
    have hik : x ∈ mapsSet D f k ∩ {x | x.2.2 ∈ face i k} := ⟨hx, hi⟩
    have hjk : x ∈ mapsSet D f k ∩ {x | x.2.2 ∈ face j k} := ⟨hx, hj⟩
    have hl := ((isFramedMap_mapsSet hid hcomp h').mapsTo x hjk).2
    rw [indicator_of_mem hjk] at hl
    have hij : toLower h' x ((f j k h').ψ (x.1, x.2.1)) ∈
        mapsSet D f j ∩ {x | x.2.2 ∈ face i j} := ⟨hl, lower_mem_face h' hi⟩
    have hc := (mem_trans_iff hcomp h h').1 (mem_of_mem_mapsSet hid (h.trans h') hx hi)
    simp only [indicator_of_mem hik, indicator_of_mem hjk, indicator_of_mem hij,
      ← hcomp i j k h h']
    exact ⟨(Map.comp_ψ _ _ hc).symm, fun t => (Map.comp_frame _ _ hc t).symm⟩

end Maps

namespace SimplexBundle

variable {D : Fin (n + 1) → Region P} {f : ∀ i j : Fin (n + 1), i ≤ j → Map (D j) (D i)}
  {hid : ∀ i, f i i le_rfl = Map.id (D i)}
  {hcomp : ∀ i j k (h : i ≤ j) (h' : j ≤ k), (f j k h').comp (f i j h) = f i k (h.trans h')}

/-- The link maps of the bundle of a chain of framed maps. -/
theorem ofMaps_of_mem {i j : Fin (n + 1)} (h : i ≤ j) {x : (P.prod (cube j)).Space}
    (hx : x ∈ (ofMaps D f hid hcomp).U j) (hi : x.2.2 ∈ face i j) :
    (ofMaps D f hid hcomp).link i j h x = (f i j h).ψ (x.1, x.2.1) ∧
      (ofMaps D f hid hcomp).frame i j h x = (f i j h).frame (x.1, x.2.1) :=
  ⟨indicator_of_mem (s := mapsSet D f j ∩ {x | x.2.2 ∈ face i j}) ⟨hx, hi⟩
      fun x => (f i j h).ψ (x.1, x.2.1),
    indicator_of_mem (s := mapsSet D f j ∩ {x | x.2.2 ∈ face i j}) ⟨hx, hi⟩
      fun x => (f i j h).frame (x.1, x.2.1)⟩

/-- The bundle of a chain of framed maps is natural in the simplex. -/
theorem ofMaps_reindex (θ : Fin (m + 1) →o Fin (n + 1)) :
    (ofMaps D f hid hcomp).reindex θ = ofMaps (fun j => D (θ j))
      (fun i j h => f (θ i) (θ j) (θ.monotone h)) (fun i => hid (θ i))
      fun i j k h h' => hcomp (θ i) (θ j) (θ k) (θ.monotone h) (θ.monotone h') := by
  have hU : ((ofMaps D f hid hcomp).reindex θ).U = mapsSet (fun j => D (θ j))
      fun i j h => f (θ i) (θ j) (θ.monotone h) := by
    funext j
    refine Set.ext fun x => ⟨fun ⟨hj, hx⟩ => ⟨hx.1, hj.1, fun i hi0 => ?_⟩,
      fun hx => ⟨⟨hx.2.1, fun h => absurd h (lt_irrefl _)⟩, hx.1, unzipMap_mem θ j hx.2.1,
        fun k hk0 => ?_⟩⟩
    · have hi : (⟨i, i.2.trans j.2⟩ : Fin (m + 1)) ≤ j := i.2.le
      exact mem_of_mem_mapsSet hid (θ.monotone hi) hx
        (unzipMap_mem_face θ hi ⟨hj.1, fun _ => hi0⟩)
    · obtain ⟨k, hk⟩ := k
      obtain ⟨i, rfl, hi⟩ := exists_eq_zero_of_unzipMap_eq_zero θ hk0
      exact hx.2.2 i hi
  refine ext_of_mem rfl hU fun i j h x hx hi => ?_
  have h₁ := (ofMaps D f hid hcomp).reindex_of_mem θ h (x := x) ⟨hi, hx.2⟩
  have h₂ := ofMaps_of_mem (hid := hid) (hcomp := hcomp) (θ.monotone h) hx.2
    (unzipMap_mem_face θ h hi)
  have h₃ := ofMaps_of_mem (D := fun j => D (θ j)) (f := fun i j h => f (θ i) (θ j) (θ.monotone h))
    (hid := fun i => hid (θ i))
    (hcomp := fun i j k h h' => hcomp (θ i) (θ j) (θ k) (θ.monotone h) (θ.monotone h')) h
      ((congrFun hU j).le hx) hi
  exact ⟨(h₁.1.trans h₂.1).trans h₃.1.symm, (h₁.2.trans h₂.2).trans h₃.2.symm⟩

end SimplexBundle

end HigherFusion.Region

end
