import Canon.Lemmas.HigherFusion.Ribbon.Strata.ConstantBundles
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Straighten

/-!
# The framed maps of the consecutive fibres of a bundle over the simplex

At the last vertex of the face between two consecutive strata the link map of a bundle over the
simplex is a framed map of the fibres over the vertices.  The bundle of a chain of framed maps gives
these maps back, and every bundle slides to the one of the chain of its framed maps.

## Main definitions

* `HigherFusion.Region.SimplexBundle.corners`: the framed maps of the consecutive fibres.

## Main results

* `HigherFusion.Region.SimplexBundle.corners_ofMaps`
* `HigherFusion.Region.SimplexBundle.straighten_eq_ofMaps`
-/

open Set

noncomputable section

namespace HigherFusion.Region.SimplexBundle

open ParameterSpace (cube IsSmooth)

variable {P Q : ParameterSpace} {n : ℕ}

/-- The framed maps of the consecutive fibres: the link maps of the consecutive strata at the last
vertices of the faces between them. -/
def corners : ∀ {n : ℕ} (b : SimplexBundle P n) (i : Fin n),
    Map (b.fibre i.succ) (b.fibre i.castSucc)
  | _ + 1, b, i => i.lastCases b.corner b.init.corners

/-- The map of the last two fibres. -/
theorem corners_last (b : SimplexBundle P (n + 1)) : b.corners (Fin.last n) = b.corner :=
  Fin.lastCases_last

/-- The maps of the other fibres are those of the last face. -/
theorem corners_castSucc (b : SimplexBundle P (n + 1)) (i : Fin n) :
    b.corners i.castSucc = b.init.corners i :=
  Fin.lastCases_castSucc i

/-- These maps are natural in the parameters. -/
theorem pull_corners (b : SimplexBundle P n) (g : Q.Point → P.Point) (hg : IsSmooth g) (i : Fin n) :
    (b.corners i).pull g hg = (b.pull g hg).corners i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => exact corners_last b ▸ corners_last (b.pull g hg) ▸ b.pull_corner g hg
    | cast i => exact corners_castSucc b i ▸ corners_castSucc (b.pull g hg) i ▸ ih b.init i

section Maps

variable {D : Fin (n + 2) → Region P} {f : ∀ i j : Fin (n + 2), i ≤ j → Map (D j) (D i)}
  {hid : ∀ i, f i i le_rfl = Map.id (D i)}
  {hcomp : ∀ i j k (h : i ≤ j) (h' : j ≤ k), (f j k h').comp (f i j h) = f i k (h.trans h')}

/-- The last stratum of the bundle of a chain of framed maps. -/
theorem top_ofMaps : (ofMaps D f hid hcomp).top =
    .ofMap (constMap (f (Fin.last n).castSucc (Fin.last _) (Fin.le_last _))) := by
  let b := (ofMaps D f hid hcomp).init
  let φ := f (Fin.last n).castSucc (Fin.last _) (Fin.le_last _)
  let g : b.LastMap (D (Fin.last _)) := constMap φ
  have hle (i : Fin (n + 1)) : i.castSucc ≤ (Fin.last n).castSucc := i.le_last
  have hg (x : (P.prod (cube (n + 1))).Space) (hx : ∀ k, x.2.2 k ∈ Icc 0 1) :
      toLower n.le_succ x x.1 ∈ g.U ↔ (x.1, x.2.1) ∈ φ.U ∧
        toLower n.le_succ x (φ.ψ (x.1, x.2.1)) ∈ mapsSet D f (Fin.last n).castSucc :=
    and_iff_right ⟨fun k => hx _, fun h => absurd h (lt_irrefl _)⟩
  have hU : (ofMaps D f hid hcomp).top.U = (TopStratum.ofMap g).U := Set.ext fun x => by
    refine ⟨fun hx => ⟨hx.1, ⟨hx.2.1, fun h => absurd h (lt_irrefl _)⟩, fun ⟨k, hk⟩ => ?_⟩,
      fun hx => ⟨hx.1, hx.2.1.1, fun k hk => ?_⟩⟩
    · have h := ((mem_trans_iff hcomp (hle k) (Fin.le_last _)).1 (hx.2.2 k hk)).1
      exact (hg x hx.2.1).2 ⟨h, φ.isFramedMap.mapsTo _ h, fun k => hx.2.1 _, fun k hk =>
        ((mem_trans_iff hcomp (hle k.castSucc) (Fin.le_last _)).1 (hx.2.2 k.castSucc hk)).2⟩
    · have h := (hg x hx.2.1.1).1 (hx.2.2 ⟨k, hk⟩)
      exact (mem_trans_iff hcomp (hle k) (Fin.le_last _)).2 ⟨h.1, mem_of_mem_mapsSet hid (hle k) h.2
        (lower_mem_face n.le_succ ⟨hx.2.1.1, fun _ => hk⟩)⟩
  refine TopStratum.ext_of_mem rfl hU fun i x hx hi => ?_
  have hx' := (TopStratum.mem_mapSet g hi).1 (hU.le hx)
  have hm := (hg x hi.1).1 hx'
  have hf := lower_mem_face n.le_succ hi
  have hψ : g.ψ (toLower n.le_succ x x.1) = φ.ψ (x.1, x.2.1) := indicator_of_mem hx' _
  have hF : g.frame (toLower n.le_succ x x.1) = φ.frame (x.1, x.2.1) := indicator_of_mem hx' _
  have h₁ := ofMaps_of_mem (hid := hid) (hcomp := hcomp) i.castSucc.le_last hx hi
  have h₂ := ofMaps_of_mem (hid := hid) (hcomp := hcomp) (hle i) hm.2 hf
  have h₃ := TopStratum.mapLink_of_mem g (hU.le hx) hi
  have h₄ := TopStratum.mapFrame_of_mem g (hU.le hx) hi
  have hc : (x.1, x.2.1) ∈ Map.compSet φ (f i.castSucc (Fin.last n).castSucc (hle i)) :=
    ⟨hm.1, mem_of_mem_mapsSet hid (hle i) hm.2 hf⟩
  have h := hcomp _ _ _ (hle i) (Fin.le_last _)
  rw [hψ] at h₃
  simp only [hψ, hF] at h₄
  refine ⟨h₁.1.trans ?_, h₁.2.trans (funext fun t => ?_)⟩
  · rw [← h]
    exact (Map.comp_ψ _ _ hc).trans (h₂.1.symm.trans h₃.symm)
  · rw [← h]
    exact (Map.comp_frame _ _ hc t).trans
      ((congrArg (· * _) (congrFun h₂.2 t).symm).trans (h₄ t).symm)

/-- The bundle of a chain of framed maps is the extension of its last face by the last map. -/
theorem extendConst_ofMaps : (ofMaps D f hid hcomp).init.extendConst
    (f (Fin.last n).castSucc (Fin.last _) (Fin.le_last _)) = ofMaps D f hid hcomp :=
  (congrArg _ top_ofMaps.symm).trans (extend_init_top _)

/-- The last of the maps of consecutive fibres of the bundle of a chain of framed maps. -/
theorem corner_ofMaps : (ofMaps D f hid hcomp).corner =
    f (Fin.last n).castSucc (Fin.last _) (Fin.le_last _) := by
  let v (s : P.Point) : (P.prod (cube (n + 1))).Point := onFace (s, 1)
  have hv (s : P.Point) : (v s).2 ∈ face n (n + 1) := onFace_mem.2
    ⟨fun k => ⟨zero_le_one, le_rfl⟩, fun h => absurd h (lt_irrefl _)⟩
  have h : ∀ x, (x.1, v x.2) ∈ (ofMaps D f hid hcomp).U (Fin.last _) ↔
      x ∈ (f (Fin.last n).castSucc (Fin.last _) (Fin.le_last _)).U := fun x =>
    ⟨fun hx => mem_of_mem_mapsSet hid (i := (Fin.last n).castSucc) (Fin.le_last _) hx (hv x.2),
      fun hx => ⟨Map.subset _ hx, (hv x.2).1, Fin.lastCases (fun _ => hx) fun k hk =>
        absurd ((dif_pos k.2).symm.trans hk) one_ne_zero⟩⟩
  have h' {x : P.Space} (hx : (x.1, v x.2) ∈ (ofMaps D f hid hcomp).U (Fin.last _)) :=
    ofMaps_of_mem (i := (Fin.last n).castSucc) (Fin.le_last _) hx (hv x.2)
  exact Map.ext_of_mem (Set.ext fun x => (and_iff_left (hv x.2)).trans (h x))
    (fun x hx => (h' hx.1).1) fun x hx => congrFun (h' hx.1).2

end Maps

/-- The maps of the consecutive fibres of the bundle of a chain of framed maps. -/
theorem corners_ofMaps {D : Fin (n + 1) → Region P}
    {f : ∀ i j : Fin (n + 1), i ≤ j → Map (D j) (D i)} {hid : ∀ i, f i i le_rfl = Map.id (D i)}
    {hcomp : ∀ i j k (h : i ≤ j) (h' : j ≤ k), (f j k h').comp (f i j h) = f i k (h.trans h')}
    (i : Fin n) :
    (ofMaps D f hid hcomp).corners i = f i.castSucc i.succ i.castSucc_le_succ := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => exact (corners_last _).trans corner_ofMaps
    | cast i =>
      exact (corners_castSucc _ i).trans (ih (hid := fun i => hid i.castSucc)
        (hcomp := fun i j k => hcomp i.castSucc j.castSucc k.castSucc) i)

/-- **A bundle with straight link maps is the bundle of the chain of its framed maps.** -/
theorem straighten_eq_ofMaps (b : SimplexBundle P n)
    {f : ∀ i j : Fin (n + 1), i ≤ j → Map (b.fibre j) (b.fibre i)}
    {hid : ∀ i, f i i le_rfl = Map.id (b.fibre i)}
    {hcomp : ∀ i j k (h : i ≤ j) (h' : j ≤ k), (f j k h').comp (f i j h) = f i k (h.trans h')}
    (hf : ∀ i : Fin n, f i.castSucc i.succ i.castSucc_le_succ = b.corners i) :
    (Operation.straighten n).obj b = ofMaps b.fibre f hid hcomp := by
  induction n with
  | zero =>
    have h0 (j : Fin (0 + 1)) : j = 0 := Fin.ext (Nat.lt_one_iff.1 j.2)
    have hU (x) (hx : x ∈ b.U 0) : x ∈ mapsSet b.fibre f 0 :=
      ⟨(b.subset 0 x hx).1, (b.subset 0 x hx).2, fun k => k.elim0⟩
    refine ext_of_mem rfl (funext fun j => Set.ext fun x => ?_) fun i j h x hx hi => ?_
    · obtain rfl := h0 j
      exact ⟨hU x, fun hx => b.generic 0 x hx.1 fun k => k.elim0⟩
    · obtain rfl := h0 j
      obtain rfl := h0 i
      have h₁ := b.refl 0 x hx
      have h₂ := (ofMaps b.fibre f hid hcomp).refl 0 x (hU x hx)
      exact ⟨h₁.1.trans h₂.1.symm, funext fun t => (h₁.2 t).trans (h₂.2 t).symm⟩
  | succ n ih =>
    have h := ih b.init (f := fun i j h => f i.castSucc j.castSucc h)
      (hid := fun i => hid i.castSucc)
      (hcomp := fun i j k => hcomp i.castSucc j.castSucc k.castSucc)
      fun i => (hf i.castSucc).trans (b.corners_castSucc i)
    have h' := (hf (Fin.last n)).trans b.corners_last
    refine (extendConst_congr h b.corner _).trans ?_
    rw [← h']
    exact extendConst_ofMaps

end HigherFusion.Region.SimplexBundle

end
