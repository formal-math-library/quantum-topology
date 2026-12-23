import Canon.Lemmas.InfinityCat.LeftStraighten.System

/-!
# Systems given on the proper chains

A chain out of a vertex of `Δ[n + 1]` is proper when its largest subset is not everything.  Every
chain out of a vertex other than `0` is proper.  Transports on the proper chains, subject to the
laws of a system, determine transports on the chains out of `0` in the box (the proper chains and
those whose subsets share a vertex other than `0` and the last one), and every extension of these
to all chains out of `0` gives a system.  The family may live on any part of `S × Δ[n + 1]`, for
example over the boundary, where all proper chains lie.  No fibration condition enters.

## Main definitions

* `InfinityCat.LeftStraighten.out.proper`, `InfinityCat.LeftStraighten.out.box`.
* `InfinityCat.LeftStraighten.PartialSystem j e X`, with `PartialSystem.boxMap`.
* `InfinityCat.LeftStraighten.PartialSystem.ofPull`: from a part to the whole.
* `InfinityCat.LeftStraighten.PartialSystem.extend`: the system of an extension of `boxMap`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet

namespace InfinityCat.LeftStraighten

variable {S : SSet.{u}} {n : ℕ}

namespace out

variable {i c c' : Fin (n + 1)} {d d' : SimplexCategoryᵒᵖ}

theorem mem_subset_last (I : (out.{u} i).obj d) (j : Fin (d.unop.len + 1)) :
    mem I j ⊆ mem I (Fin.last _) :=
  subsetCube.chain_mono I.1 (Fin.le_last j)

/-- The proper chains: the largest subset is not everything. -/
def proper (i : Fin (n + 1)) : (out.{u} i).Subcomplex where
  obj d := {I | mem I (Fin.last d.unop.len) ≠ Finset.univ}
  map θ I hI h := hI (Finset.univ_subset_iff.1 (by
    rw [← h]
    exact mem_subset_last I _))

theorem mem_proper_iff (I : (out.{u} i).obj d) :
    I ∈ (proper i).obj d ↔ mem I (Fin.last _) ≠ Finset.univ :=
  Iff.rfl

theorem mem_proper_of_notMem {I : (out.{u} i).obj d} {v : Fin (n + 1)}
    (hv : v ∉ mem I (Fin.last _)) : I ∈ (proper i).obj d :=
  fun h => hv (h ▸ Finset.mem_univ v)

theorem mem_proper_of_ne_zero (hi : i ≠ 0) (I : (out.{u} i).obj d) : I ∈ (proper i).obj d :=
  mem_proper_of_notMem fun h => hi (le_antisymm (le_of_mem I h) (Fin.zero_le i))

theorem below_mem_subset (h : i ≤ c) (I : (out.{u} i).obj d) {j : Fin (d.unop.len + 1)}
    (hc : c ∈ mem I j) : mem ((below i c h).app d I) j ⊆ mem I j := by
  intro k hk
  rw [mem_below, Finset.mem_insert, Finset.mem_filter] at hk
  obtain rfl | hk := hk
  · exact hc
  · exact hk.1

theorem below_mem_proper (h : i ≤ c) {I : (out.{u} i).obj d} (hI : I ∈ (proper i).obj d)
    (hc : ∀ j, c ∈ mem I j) : (below i c h).app d I ∈ (proper i).obj d := fun hu =>
  hI (Finset.univ_subset_iff.1 (hu ▸ below_mem_subset h I (hc _)))

theorem below_mem_proper_of_ne_last (h : i ≤ c) (hl : c ≠ Fin.last n) (I : (out.{u} i).obj d) :
    (below i c h).app d I ∈ (proper i).obj d := by
  refine mem_proper_of_notMem (v := Fin.last n) fun hu => ?_
  rw [mem_below, Finset.mem_insert, Finset.mem_filter] at hu
  obtain hu | ⟨-, hu⟩ := hu
  · exact hl hu.symm
  · exact hl (le_antisymm (Fin.le_last c) hu)

theorem single_mem_proper (i : Fin (n + 2)) (d : SimplexCategoryᵒᵖ) :
    single.{u} i d ∈ (proper i).obj d := by
  obtain ⟨v, hv⟩ := exists_ne i
  exact mem_proper_of_notMem (v := v) (by simpa using hv)

/-- Cutting below two vertices is cutting below the smaller one. -/
theorem below_below (h : i ≤ c) (h' : i ≤ c') (hcc : c ≤ c') (I : (out.{u} i).obj d) :
    (below i c h).app d ((below i c' h').app d I) = (below i c h).app d I := by
  refine ext fun j => Finset.ext fun k => ?_
  simp only [mem_below, Finset.mem_insert, Finset.mem_filter]
  constructor
  · rintro (rfl | ⟨rfl | ⟨hk, -⟩, hkc⟩)
    · exact Or.inl rfl
    · exact Or.inl (le_antisymm hkc hcc)
    · exact Or.inr ⟨hk, hkc⟩
  · rintro (rfl | ⟨hk, hkc⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inr ⟨hk, hkc.trans hcc⟩, hkc⟩

/-- Cutting above a vertex what lies below a larger one. -/
theorem above_below (h' : i ≤ c') (hcc : c ≤ c') (I : (out.{u} i).obj d) :
    (above i c).app d ((below i c' h').app d I) = (below c c' hcc).app d ((above i c).app d I) := by
  refine ext fun j => Finset.ext fun k => ?_
  simp only [mem_below, mem_above, Finset.mem_insert, Finset.mem_filter]
  constructor
  · rintro (rfl | ⟨rfl | ⟨hk, hkc'⟩, hck⟩)
    · exact Or.inr ⟨Or.inl rfl, hcc⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inr ⟨hk, hck⟩, hkc'⟩
  · rintro (rfl | ⟨rfl | ⟨hk, hck⟩, hkc'⟩)
    · exact Or.inr ⟨Or.inl rfl, hcc⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inr ⟨hk, hkc'⟩, hck⟩

/-- Cutting above two vertices is cutting above the larger one. -/
theorem above_above (hcc : c ≤ c') (I : (out.{u} i).obj d) :
    (above c c').app d ((above i c).app d I) = (above i c').app d I := by
  refine ext fun j => Finset.ext fun k => ?_
  simp only [mem_above, Finset.mem_insert, Finset.mem_filter]
  constructor
  · rintro (rfl | ⟨rfl | ⟨hk, -⟩, hck⟩)
    · exact Or.inl rfl
    · exact Or.inl (le_antisymm hcc hck)
    · exact Or.inr ⟨hk, hck⟩
  · rintro (rfl | ⟨hk, hck⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inr ⟨hk, hcc.trans hck⟩, hck⟩

/-- A chain out of `c` below `c` is the constant one. -/
theorem below_self (I : (out.{u} c).obj d) : (below c c le_rfl).app d I = single c d :=
  eq_single _ fun j => maxHom_below _ I j

/-- A chain out of `c` is its part above `c`. -/
theorem above_self (I : (out.{u} c).obj d) : (above c c).app d I = I := by
  refine ext fun j => Finset.ext fun k => ?_
  simp only [mem_above, Finset.mem_insert, Finset.mem_filter]
  exact ⟨fun h => h.elim (fun h => h ▸ self_mem I j) And.left,
    fun h => Or.inr ⟨h, le_of_mem I h⟩⟩

/-- A chain through the last vertex is its part below it. -/
theorem below_last (I : (out.{u} i).obj d) (hc : ∀ j, Fin.last n ∈ mem I j) :
    (below i (Fin.last n) (Fin.le_last i)).app d I = I := by
  refine ext fun j => Finset.ext fun k => ?_
  simp only [mem_below, Finset.mem_insert, Finset.mem_filter]
  exact ⟨fun h => h.elim (fun h => h ▸ hc j) And.left, fun h => Or.inr ⟨h, Fin.le_last k⟩⟩

/-- The part above the last vertex is constant. -/
theorem above_last (I : (out.{u} i).obj d) :
    (above i (Fin.last n)).app d I = single (Fin.last n) d :=
  eq_single _ fun _ => le_antisymm (Fin.le_last _) (le_of_mem _ (maxHom_mem _ _))

/-- The box of chains out of `0`: the proper chains and those whose subsets share a vertex other
than `0` and the last one. -/
def box (n : ℕ) : (out.{u} (0 : Fin (n + 2))).Subcomplex where
  obj d := {I | I ∈ (proper 0).obj d ∨ ∃ c, c ≠ 0 ∧ c ≠ Fin.last (n + 1) ∧ ∀ j, c ∈ mem I j}
  map θ _ hI := hI.imp (fun h => (proper 0).map θ h)
    fun ⟨c, h₀, h₁, hc⟩ => ⟨c, h₀, h₁, fun _ => hc _⟩

/-- Under the identification with the cube, the box is the cube without one face. -/
theorem toCube_mem_boxZero_iff (I : (out.{u} (0 : Fin (n + 2))).obj d) :
    (toCube (n + 1)).app d I ∈ (subsetCube.boxZero n).obj d ↔ I ∈ (box n).obj d := by
  rw [subsetCube.mem_boxZero_iff]
  refine or_congr ?_ ⟨?_, ?_⟩
  · rw [mem_proper_iff, not_iff_not, Finset.eq_univ_iff_forall, Finset.eq_univ_iff_forall]
    simp only [mem_toCube_iff]
    exact ⟨fun h k => Fin.cases (self_mem I _) h k, fun h k => h _⟩
  · rintro ⟨c, hc, hmem⟩
    rw [mem_toCube_iff] at hmem
    exact ⟨c.succ, Fin.succ_ne_zero c, fun h => hc (Fin.succ_inj.1 (h.trans (Fin.succ_last n).symm)),
      fun j => subsetCube.chain_mono I.1 (Fin.zero_le j) hmem⟩
  · rintro ⟨c, h₀, h₁, hc⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 h₀
    refine ⟨k, fun h => h₁ (h ▸ Fin.succ_last n), ?_⟩
    rw [mem_toCube_iff]
    exact hc 0

end out

/-- Transports on the proper chains, subject to the laws of a system, in a family over a part
`j : B ⟶ S ⊗ Δ[n + 1]`. -/
structure PartialSystem {B : SSet.{u}} (j : B ⟶ S ⊗ Δ[n + 1]) (e : Family B)
    (X : Fin (n + 2) → Over S) where
  /-- The transport along the proper chains out of a vertex. -/
  map (i : Fin (n + 2)) : (X i).left ⊗ (out.proper.{u} i : SSet.{u}) ⟶ e.total
  map_proj (i : Fin (n + 2)) :
    map i ≫ e.proj ≫ j = (X i).hom ⊗ₘ ((out.proper i).ι ≫ out.maxMap i)
  existsUnique (i : Fin (n + 2)) {d : SimplexCategoryᵒᵖ} (t : e.total.obj d) :
    (j.app d t.1).2 = stdSimplex.const (n + 1) i d →
      ∃! x, (map i).app d (x, ⟨out.single i d, out.single_mem_proper i d⟩) = t
  split {i c : Fin (n + 2)} (h : i ≤ c) {d : SimplexCategoryᵒᵖ} (x : (X i).left.obj d)
    (I : (out.{u} i).obj d) (hI : I ∈ (out.proper i).obj d) (y : (X c).left.obj d)
    (hc : ∀ j, c ∈ out.mem I j) (ha : (out.above i c).app d I ∈ (out.proper c).obj d) :
    (map c).app d (y, ⟨out.single c d, out.single_mem_proper c d⟩) =
        (map i).app d (x, ⟨(out.below i c h).app d I, out.below_mem_proper h hI hc⟩) →
      (map c).app d (y, ⟨(out.above i c).app d I, ha⟩) = (map i).app d (x, ⟨I, hI⟩)

namespace PartialSystem

variable {B : SSet.{u}} {j : B ⟶ S ⊗ Δ[n + 1]} {e : Family B} {X : Fin (n + 2) → Over S}
  (p : PartialSystem j e X)

/-- The transport of a simplex along a proper chain. -/
def app (i : Fin (n + 2)) {d : SimplexCategoryᵒᵖ} (x : (X i).left.obj d) (I : (out.{u} i).obj d)
    (hI : I ∈ (out.proper i).obj d) : e.total.obj d :=
  (p.map i).app d (x, ⟨I, hI⟩)

theorem app_congr {i : Fin (n + 2)} {d : SimplexCategoryᵒᵖ} (x : (X i).left.obj d)
    {I J : (out.{u} i).obj d} (h : I = J) (hI : I ∈ (out.proper i).obj d)
    (hJ : J ∈ (out.proper i).obj d) : p.app i x I hI = p.app i x J hJ := by
  subst h; rfl

/-- A transported simplex lies over the simplex and the largest elements of the chain. -/
theorem proj_app (i : Fin (n + 2)) {d : SimplexCategoryᵒᵖ} (x : (X i).left.obj d)
    (I : (out.{u} i).obj d) (hI : I ∈ (out.proper i).obj d) :
    j.app d (p.app i x I hI).1 = ((X i).hom.app d x, (out.maxMap i).app d I) :=
  congrArg (fun φ : (X i).left ⊗ (out.proper.{u} i : SSet.{u}) ⟶ S ⊗ Δ[n + 1] =>
    φ.app d (x, ⟨I, hI⟩)) (p.map_proj i)

/-- Transported simplices are natural. -/
theorem app_map (i : Fin (n + 2)) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (x : (X i).left.obj d) (I : (out.{u} i).obj d) (hI : I ∈ (out.proper i).obj d) :
    e.total.map θ (p.app i x I hI) =
      p.app i ((X i).left.map θ x) ((out.{u} i).map θ I) ((out.proper i).map θ hI) :=
  (NatTrans.naturality_apply (p.map i) θ
    ((x, ⟨I, hI⟩) : ((X i).left ⊗ (out.proper.{u} i : SSet.{u})).obj d)).symm

/-- Two transported simplices at a vertex are equal only for equal simplices. -/
theorem eq_of_app_single {i : Fin (n + 2)} {d : SimplexCategoryᵒᵖ} {x x' : (X i).left.obj d}
    (h : p.app i x (out.single i d) (out.single_mem_proper i d) =
      p.app i x' (out.single i d) (out.single_mem_proper i d)) : x = x' :=
  (p.existsUnique i _ (by
    exact (congrArg Prod.snd (p.proj_app i x' _ _)).trans (out.maxMap_single i))).unique h rfl

/-- The value of the transport on a chain out of `0` in the box: its value if the chain is
proper, else the one forced by a shared vertex. -/
def IsBoxValue {d : SimplexCategoryᵒᵖ} (x : (X 0).left.obj d)
    (I : (out.{u} (0 : Fin (n + 2))).obj d) (z : e.total.obj d) : Prop :=
  (∃ h : I ∈ (out.proper 0).obj d, z = p.app 0 x I h) ∨
    ∃ (c : Fin (n + 2)) (h₀ : c ≠ 0)
      (hb : (out.below 0 c (Fin.zero_le c)).app d I ∈ (out.proper 0).obj d)
      (w : (X c).left.obj d), (∀ j, c ∈ out.mem I j) ∧
        p.app c w (out.single c d) (out.single_mem_proper c d) =
          p.app 0 x ((out.below 0 c (Fin.zero_le c)).app d I) hb ∧
        z = p.app c w ((out.above 0 c).app d I) (out.mem_proper_of_ne_zero h₀ _)

variable {d : SimplexCategoryᵒᵖ} {x : (X 0).left.obj d} {I : (out.{u} (0 : Fin (n + 2))).obj d}

/-- The values forced by two shared vertices, in their order, agree. -/
theorem app_above_eq {c c' : Fin (n + 2)} (hcc : c ≤ c') (h₀ : c ≠ 0) (h₀' : c' ≠ 0)
    (hc : ∀ j, c ∈ out.mem I j) (hc' : ∀ j, c' ∈ out.mem I j)
    (hb : (out.below 0 c (Fin.zero_le c)).app d I ∈ (out.proper 0).obj d)
    (hb' : (out.below 0 c' (Fin.zero_le c')).app d I ∈ (out.proper 0).obj d)
    (w : (X c).left.obj d) (w' : (X c').left.obj d)
    (hw : p.app c w (out.single c d) (out.single_mem_proper c d) =
      p.app 0 x ((out.below 0 c (Fin.zero_le c)).app d I) hb)
    (hw' : p.app c' w' (out.single c' d) (out.single_mem_proper c' d) =
      p.app 0 x ((out.below 0 c' (Fin.zero_le c')).app d I) hb') :
    p.app c w ((out.above 0 c).app d I) (out.mem_proper_of_ne_zero h₀ _) =
      p.app c' w' ((out.above 0 c').app d I) (out.mem_proper_of_ne_zero h₀' _) := by
  have hcmem : ∀ j, c ∈ out.mem ((out.below 0 c' (Fin.zero_le c')).app d I) j := fun j =>
    Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hc j, hcc⟩)
  have hbelow := out.below_below (Fin.zero_le c) (Fin.zero_le c') hcc I
  have h₁ := p.split (Fin.zero_le c) x _ hb' w hcmem (out.mem_proper_of_ne_zero h₀ _)
    (hw.trans (p.app_congr x hbelow.symm _ (out.below_mem_proper (Fin.zero_le c) hb' hcmem)))
  have hc'mem : ∀ j, c' ∈ out.mem ((out.above 0 c).app d I) j := fun j =>
    Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hc' j, hcc⟩)
  have h₂ := p.split hcc w ((out.above 0 c).app d I) (out.mem_proper_of_ne_zero h₀ _) w' hc'mem
    (out.mem_proper_of_ne_zero h₀' _) (hw'.trans (h₁.symm.trans
      (p.app_congr w (out.above_below (Fin.zero_le c') hcc I) _ _)))
  exact h₂.symm.trans (p.app_congr w' (out.above_above hcc I) _ _)

/-- The value on the box is unique. -/
theorem IsBoxValue.unique {z z' : e.total.obj d} (hz : p.IsBoxValue x I z)
    (hz' : p.IsBoxValue x I z') : z = z' := by
  obtain ⟨h, rfl⟩ | ⟨c, h₀, hb, w, hc, hw, rfl⟩ := hz <;>
    obtain ⟨h', rfl⟩ | ⟨c', h₀', hb', w', hc', hw', rfl⟩ := hz'
  · rfl
  · exact (p.split _ x I h w' hc' _ hw').symm
  · exact p.split _ x I h' w hc _ hw
  · rcases le_total c c' with hcc | hcc
    · exact p.app_above_eq hcc h₀ h₀' hc hc' hb hb' w w' hw hw'
    · exact (p.app_above_eq hcc h₀' h₀ hc' hc hb' hb w' w hw' hw).symm

/-- The value on the box exists. -/
theorem exists_isBoxValue (x : (X 0).left.obj d) (hI : I ∈ (out.box n).obj d) :
    ∃ z, p.IsBoxValue x I z := by
  obtain h | ⟨c, h₀, h₁, hc⟩ := hI
  · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
  · have hb := out.below_mem_proper_of_ne_last (Fin.zero_le c) h₁ I
    obtain ⟨w, hw, -⟩ := p.existsUnique c
      (p.app 0 x ((out.below 0 c (Fin.zero_le c)).app d I) hb)
      ((congrArg Prod.snd (p.proj_app 0 x _ hb)).trans
        ((out.maxMap_eq_iff _ _).2 fun j => out.maxHom_below _ I j))
    exact ⟨_, Or.inr ⟨c, h₀, hb, w, hc, hw, rfl⟩⟩

/-- The value on the box is natural. -/
theorem IsBoxValue.map {z : e.total.obj d} (hz : p.IsBoxValue x I z) {d' : SimplexCategoryᵒᵖ}
    (θ : d ⟶ d') :
    p.IsBoxValue ((X 0).left.map θ x) ((out.{u} (0 : Fin (n + 2))).map θ I) (e.total.map θ z) := by
  obtain ⟨h, rfl⟩ | ⟨c, h₀, hb, w, hc, hw, rfl⟩ := hz
  · exact Or.inl ⟨_, p.app_map 0 θ x I h⟩
  · have hnat := (NatTrans.naturality_apply (out.below.{u} 0 c (Fin.zero_le c)) θ I).symm
    refine Or.inr ⟨c, h₀, hnat ▸ (out.proper 0).map θ hb, (X c).left.map θ w, fun j => hc _, ?_, ?_⟩
    · refine Eq.trans ?_ ((p.app_map 0 θ x _ hb).trans (p.app_congr _ hnat _ _))
      rw [← hw, p.app_map]
      exact p.app_congr _ (out.map_single c θ).symm _ _
    · have hnat' := (NatTrans.naturality_apply (out.above.{u} 0 c) θ I).symm
      exact (p.app_map c θ w ((out.above 0 c).app d I) (out.mem_proper_of_ne_zero h₀ _)).trans
        (p.app_congr ((X c).left.map θ w) hnat' _ _)

/-- The value on the box lies over the simplex and the largest elements of the chain. -/
theorem IsBoxValue.proj {z : e.total.obj d} (hz : p.IsBoxValue x I z) :
    j.app d z.1 = ((X 0).hom.app d x, (out.maxMap 0).app d I) := by
  obtain ⟨h, rfl⟩ | ⟨c, h₀, hb, w, hc, hw, rfl⟩ := hz
  · exact p.proj_app 0 x I h
  · rw [p.proj_app, out.maxMap_above I hc]
    refine Prod.ext ?_ rfl
    exact (Prod.mk.inj ((p.proj_app _ w _ _).symm.trans
      ((congrArg (fun z : e.total.obj d => j.app d z.1) hw).trans (p.proj_app _ x _ _)))).1

/-- The transport on the box of chains out of `0`. -/
noncomputable def boxMap : (X 0).left ⊗ (out.box.{u} n : SSet.{u}) ⟶ e.total where
  app _ := ↾fun t => (p.exists_isBoxValue t.1 t.2.2).choose
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun t => ?_
    refine IsBoxValue.unique p ?_
      (IsBoxValue.map p (p.exists_isBoxValue t.1 t.2.2).choose_spec θ)
    exact Exists.choose_spec _

/-- The transport on the box takes the box values. -/
theorem isBoxValue_boxMap (x : (X 0).left.obj d) (I : (out.box.{u} n : SSet.{u}).obj d) :
    p.IsBoxValue x I.1 (p.boxMap.app d (x, I)) :=
  (p.exists_isBoxValue x I.2).choose_spec

@[reassoc]
theorem boxMap_proj : p.boxMap ≫ e.proj ≫ j = (X 0).hom ⊗ₘ ((out.box n).ι ≫ out.maxMap 0) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_)
  exact IsBoxValue.proj p (p.isBoxValue_boxMap t.1 t.2)

/-- The transport on the box is the given one on proper chains. -/
theorem boxMap_eq_app (x : (X 0).left.obj d) (I : (out.box.{u} n : SSet.{u}).obj d)
    (h : I.1 ∈ (out.proper 0).obj d) : p.boxMap.app d (x, I) = p.app 0 x I.1 h :=
  IsBoxValue.unique p (p.isBoxValue_boxMap x I) (Or.inl ⟨h, rfl⟩)

/-- Transports in the restriction to a part that contains all vertices give transports in the
family itself. -/
def ofPull {B : SSet.{u}} {j : B ⟶ S ⊗ Δ[n + 1]} [Mono j] {e : Family (S ⊗ Δ[n + 1])}
    {X : Fin (n + 2) → Over S} (p : PartialSystem j (e.pull j) X)
    (hj : ∀ (i : Fin (n + 2)) (d : SimplexCategoryᵒᵖ) (s : S.obj d),
      ∃ b, j.app d b = (s, stdSimplex.const (n + 1) i d)) :
    PartialSystem (𝟙 _) e X where
  map i := p.map i ≫ e.pullMap j
  map_proj i := by
    rw [Category.comp_id, Category.assoc, Family.pullMap_proj]
    exact p.map_proj i
  existsUnique i d t ht := by
    obtain ⟨b, hb⟩ := hj i d t.1.1
    have hb' : t.1 = j.app d b :=
      (show t.1 = (t.1.1, stdSimplex.const (n + 1) i d) from Prod.ext rfl ht).trans hb.symm
    let t' : (e.pull j).total.obj d := ⟨b, e.transport hb' t.2⟩
    have ht' : (e.pullMap j).app d t' = t := e.mk_transport hb' t.2
    obtain ⟨x, hx, huniq⟩ := p.existsUnique i t' ((congrArg Prod.snd hb).trans rfl)
    refine ⟨x, (congrArg ((e.pullMap j).app d) hx).trans ht', fun x' hx' => huniq x' ?_⟩
    refine Family.pull_total_ext e j ((mono_iff_injective (j.app d)).1 inferInstance ?_)
      (Eq.trans hx' ht'.symm)
    exact (congrArg Sigma.fst hx').trans hb'
  split h _ x I hI y hc ha hy := by
    refine congrArg ((e.pullMap j).app _) (p.split h x I hI y hc ha
      (Family.pull_total_ext e j ((mono_iff_injective (j.app _)).1 inferInstance ?_) hy))
    exact congrArg Sigma.fst hy

section Extend

variable {e : Family (S ⊗ Δ[n + 1])} {X : Fin (n + 2) → Over S}
  (p : PartialSystem (𝟙 (S ⊗ Δ[n + 1])) e X)
  (L : (X 0).left ⊗ out.{u} (0 : Fin (n + 2)) ⟶ e.total)

/-- The transports of an extension to all chains out of `0`. -/
def extendMap (i : Fin (n + 2)) : (X i).left ⊗ out.{u} i ⟶ e.total :=
  Fin.cases (motive := fun i => (X i).left ⊗ out.{u} i ⟶ e.total) L
    (fun a => (X a.succ).left ◁ Subfunctor.lift (𝟙 (out.{u} a.succ))
      (fun d => by rintro _ ⟨I, rfl⟩; exact out.mem_proper_of_ne_zero (Fin.succ_ne_zero a) I) ≫
        p.map a.succ) i

theorem extendMap_zero : p.extendMap L 0 = L :=
  Fin.cases_zero

theorem extendMap_of_ne_zero {i : Fin (n + 2)} (hi : i ≠ 0) {d : SimplexCategoryᵒᵖ}
    (x : (X i).left.obj d) (I : (out.{u} i).obj d) :
    (p.extendMap L i).app d (x, I) = p.app i x I (out.mem_proper_of_ne_zero hi I) := by
  obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 hi
  rw [extendMap, Fin.cases_succ]
  rfl

variable (hLp : L ≫ e.proj = (X 0).hom ⊗ₘ out.maxMap 0)
  (hL : (X 0).left ◁ (out.box n).ι ≫ L = p.boxMap)

include hL in
theorem extendMap_of_mem_proper (i : Fin (n + 2)) {d : SimplexCategoryᵒᵖ}
    (x : (X i).left.obj d) (I : (out.{u} i).obj d) (hI : I ∈ (out.proper i).obj d) :
    (p.extendMap L i).app d (x, I) = p.app i x I hI := by
  by_cases hi : i = 0
  · subst hi
    rw [extendMap_zero]
    exact (congrArg (fun φ : (X 0).left ⊗ (out.box.{u} n : SSet.{u}) ⟶ e.total =>
      φ.app d (x, ⟨I, Or.inl hI⟩)) hL).trans (p.boxMap_eq_app x ⟨I, Or.inl hI⟩ hI)
  · exact p.extendMap_of_ne_zero L hi x I

/-- An extension of the transport on the box to all chains out of `0` gives a system. -/
def extend : System e X where
  map := p.extendMap L
  map_proj i := by
    by_cases hi : i = 0
    · subst hi
      rw [extendMap_zero]
      exact hLp
    · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_)
      exact (congrArg Sigma.fst (p.extendMap_of_ne_zero L hi t.1 t.2)).trans (p.proj_app i t.1 t.2 _)
  existsUnique i d t ht := by
    obtain ⟨x, hx, huniq⟩ := p.existsUnique i t ht
    exact ⟨x, (p.extendMap_of_mem_proper L hL i x _ (out.single_mem_proper i d)).trans hx,
      fun x' hx' => huniq x'
        ((p.extendMap_of_mem_proper L hL i x' _ (out.single_mem_proper i d)).symm.trans hx')⟩
  split {i c} h {d} x I y hc hy := by
    have hsingle := p.extendMap_of_mem_proper L hL c y _ (out.single_mem_proper c d)
    have hprop : I ∈ (out.proper i).obj d → ∀ (hca : (out.above i c).app d I ∈ (out.proper c).obj d),
        (p.extendMap L c).app d (y, (out.above i c).app d I) = (p.extendMap L i).app d (x, I) :=
      fun hI hca => by
        rw [p.extendMap_of_mem_proper L hL c y _ hca, p.extendMap_of_mem_proper L hL i x I hI]
        exact p.split h x I hI y hc hca (hsingle.symm.trans (hy.trans
          (p.extendMap_of_mem_proper L hL i x _ (out.below_mem_proper h hI hc))))
    by_cases hi : i = 0
    · subst hi
      by_cases hc₀ : c = 0
      · subst hc₀
        rw [out.below_self] at hy
        rw [out.above_self, p.eq_of_app_single (hsingle.symm.trans
          (hy.trans (p.extendMap_of_mem_proper L hL 0 x _ (out.single_mem_proper 0 d))))]
      · by_cases hc₁ : c = Fin.last (n + 1)
        · subst hc₁
          rw [out.above_last, hy, out.below_last I hc]
        · rw [extendMap_of_ne_zero p L hc₀]
          have hbox : I ∈ (out.box n).obj d := Or.inr ⟨c, hc₀, hc₁, hc⟩
          have hb := out.below_mem_proper_of_ne_last h hc₁ I
          refine (IsBoxValue.unique p (Or.inr ⟨c, hc₀, hb, y, hc, ?_, rfl⟩)
            (p.isBoxValue_boxMap x ⟨I, hbox⟩)).trans ?_
          · exact hsingle.symm.trans (hy.trans (p.extendMap_of_mem_proper L hL 0 x _ hb))
          · rw [extendMap_zero]
            exact (congrArg (fun φ : (X 0).left ⊗ (out.box.{u} n : SSet.{u}) ⟶ e.total =>
              φ.app d (x, ⟨I, hbox⟩)) hL).symm
    · have hc₀ : c ≠ 0 := fun hc₀ => hi (le_antisymm (h.trans_eq hc₀) (Fin.zero_le i))
      exact hprop (out.mem_proper_of_ne_zero hi I) (out.mem_proper_of_ne_zero hc₀ _)

/-- The system of an extension is the given one on proper chains. -/
theorem extend_map_app (i : Fin (n + 2)) {d : SimplexCategoryᵒᵖ} (x : (X i).left.obj d)
    (I : (out.{u} i).obj d) (hI : I ∈ (out.proper i).obj d) :
    ((p.extend L hLp hL).map i).app d (x, I) = p.app i x I hI :=
  p.extendMap_of_mem_proper L hL i x I hI

end Extend

end PartialSystem

end InfinityCat.LeftStraighten
