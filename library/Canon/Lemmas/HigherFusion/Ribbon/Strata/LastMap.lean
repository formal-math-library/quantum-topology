import Canon.Lemmas.HigherFusion.Ribbon.Regions.BundleIso
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Extension
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Vertices

/-!
# Extension of a bundle by a map to its last stratum

A framed map from the product of a region with the cube to the resolution of the last stratum of a
bundle over the `n`-simplex extends this bundle to one over the `(n + 1)`-simplex: the link maps of
the new stratum are those of the last one after the map.  The map slides to a map that is the same
over the whole cube, its value at the last vertex.

## Main definitions

* `HigherFusion.Region.SimplexBundle.LastMap b D`: the framed maps from `D` to the last stratum.
* `HigherFusion.Region.TopStratum.ofMap g`: the new stratum.
* `HigherFusion.Region.TopStratum.lastMap d`: the map that a new stratum gives.
* `HigherFusion.Region.SimplexBundle.slideMap`: the slide of a map to its value at the last vertex.
* `HigherFusion.Region.SimplexBundle.extendConst b f`: the extension by a map of the last fibre.

## Main results

* `HigherFusion.Region.SimplexBundle.slideMap_zero`,
  `HigherFusion.Region.SimplexBundle.slideMap_one`
-/

open Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube line IsSmooth isSmooth_fst)

variable {P Q : ParameterSpace} {n : ℕ}

namespace SimplexBundle

variable (b : SimplexBundle P n) {D : Region P}

/-- The framed maps from the product of the region `D` with the cube to the resolution of the last
stratum of a bundle. -/
abbrev LastMap (D : Region P) : Type :=
  Map (resolved D {x : (P.prod (cube n)).Space | x.2.2 ∈ face n n})
    (resolved (b.fibre (Fin.last n)) (b.U (Fin.last n)))

end SimplexBundle

namespace TopStratum

variable {b : SimplexBundle P n} {D : Region P} (g : b.LastMap D)

/-- The resolution of the stratum given by a map. -/
def mapSet : Set (P.prod (cube (n + 1))).Space :=
  {x | (x.1, x.2.1) ∈ D.space ∧ x.2.2 ∈ face (n + 1) (n + 1) ∧
    ((∃ k, x.2.2 k = 0) → toLower n.le_succ x x.1 ∈ g.U)}

/-- The link maps of the stratum given by a map. -/
def mapLink (i : Fin (n + 1)) : (P.prod (cube (n + 1))).Space → Fin 3 → ℝ :=
  (mapSet g ∩ {x | x.2.2 ∈ face i (n + 1)}).indicator fun x =>
    b.link i (Fin.last n) (Fin.le_last i) (toLower n.le_succ x (g.ψ (toLower n.le_succ x x.1)))

/-- Their homotopies of frames. -/
def mapFrame (i : Fin (n + 1)) :
    (P.prod (cube (n + 1))).Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  (mapSet g ∩ {x | x.2.2 ∈ face i (n + 1)}).indicator fun x t =>
    b.frame i (Fin.last n) (Fin.le_last i)
      (toLower n.le_succ x (g.ψ (toLower n.le_succ x x.1))) t * g.frame (toLower n.le_succ x x.1) t

/-- The resolution of the stratum over a face. -/
theorem mem_mapSet {i : Fin (n + 1)} {x : (P.prod (cube (n + 1))).Space}
    (hi : x.2.2 ∈ face i (n + 1)) : x ∈ mapSet g ↔ toLower n.le_succ x x.1 ∈ g.U :=
  ⟨fun hx => hx.2.2 ⟨i, hi.2 i.2⟩, fun hx => ⟨(g.subset hx).1,
    ⟨hi.1, fun h => absurd h (lt_irrefl _)⟩, fun _ => hx⟩⟩

/-- The link maps of the stratum given by a map are framed maps. -/
theorem isFramedMap_mapLink (i : Fin (n + 1)) :
    IsFramedMap (resolved D {x | x.2.2 ∈ face i (n + 1)})
      ((resolved (b.fibre i) (b.U i)).pull (Prod.map id (lower i.2.le)))
      (mapSet g ∩ {x | x.2.2 ∈ face i (n + 1)}) (mapLink g i) (mapFrame g i) := by
  have hq := isSmooth_lower (P := P) n.le_succ
  have h₁ := (Map.isFramedMap_pull g hq).restrictParam (S := {s | s.2 ∈ face i (n + 1)})
    (R' := resolved D {x | x.2.2 ∈ face i (n + 1)})
    (K' := (resolved (b.fibre (Fin.last n))
      (b.U (Fin.last n) ∩ {x | x.2.2 ∈ face i n})).pull (Prod.map id (lower n.le_succ)))
    (U' := mapSet g ∩ {x | x.2.2 ∈ face i (n + 1)})
    ((isClosed_face _ _).preimage continuous_snd)
    (fun x => ⟨fun hx => ⟨hx.2, (mem_mapSet g hx.2).1 hx.1⟩, fun hx =>
      ⟨(mem_mapSet g hx.1).2 hx.2, hx.1⟩⟩)
    (fun x => ⟨fun hx => ⟨hx.2, hx.1, fun k => hx.2.1 (k.castLE n.le_succ), fun h =>
      absurd h (lt_irrefl _)⟩, fun hx => ⟨hx.2.1, hx.1⟩⟩)
    (fun x hx => ⟨hx.1, hx.2.1⟩) (fun x hx hS => ⟨hx.1, hx.2, lower_mem_face n.le_succ hS⟩)
    rfl rfl rfl rfl
  obtain ⟨O, hO, hU⟩ := (b.isFramedMap i (Fin.last n) (Fin.le_last i)).exists_isOpen
  have h₂ := (b.isFramedMap i (Fin.last n) (Fin.le_last i)).congr_source
    (R' := resolved (b.fibre (Fin.last n)) (b.U (Fin.last n) ∩ {x | x.2.2 ∈ face i n})) rfl rfl hO
    (hU.trans_subset inter_subset_left) (Set.ext fun x => ⟨fun hx => ⟨hx.1, hx.2.1, hx.2.2.2⟩,
      fun hx => ⟨hx.1, hx.2.1, hU.ge hx⟩⟩)
  have h₃ := h₁.comp (Map.isFramedMap_pull ⟨_, _, _, h₂⟩ hq) fun x hx => (h₁.mapsTo x hx).2
  refine (congrArg₂ (IsFramedMap _ _ _) (indicator_congr fun x hx => ?_)
    (indicator_congr fun x hx => funext fun t => ?_)).mp h₃
  · have e := indicator_of_mem hx fun x => g.ψ (toLower n.le_succ x x.1)
    exact congrArg (fun y => b.link i (Fin.last n) _ (toLower n.le_succ x y)) e
  · have e := indicator_of_mem hx fun x => g.ψ (toLower n.le_succ x x.1)
    have e' := indicator_of_mem hx fun x => g.frame (toLower n.le_succ x x.1)
    exact congrArg₂ (· * ·) (congrArg (fun y => b.frame i (Fin.last n) _ (toLower n.le_succ x y) t)
      e) (congrFun e' t)

/-- The link maps on the faces. -/
theorem mapLink_of_mem {i : Fin (n + 1)} {x : (P.prod (cube (n + 1))).Space} (hx : x ∈ mapSet g)
    (hi : x.2.2 ∈ face i (n + 1)) : mapLink g i x =
      b.link i (Fin.last n) (Fin.le_last i)
        (toLower n.le_succ x (g.ψ (toLower n.le_succ x x.1))) :=
  indicator_of_mem (s := mapSet g ∩ {x | x.2.2 ∈ face i (n + 1)}) ⟨hx, hi⟩ fun x =>
    b.link i (Fin.last n) (Fin.le_last i) (toLower n.le_succ x (g.ψ (toLower n.le_succ x x.1)))

/-- Their homotopies of frames on the faces. -/
theorem mapFrame_of_mem {i : Fin (n + 1)} {x : (P.prod (cube (n + 1))).Space} (hx : x ∈ mapSet g)
    (hi : x.2.2 ∈ face i (n + 1)) (t : unitInterval) : mapFrame g i x t =
      b.frame i (Fin.last n) (Fin.le_last i)
        (toLower n.le_succ x (g.ψ (toLower n.le_succ x x.1))) t *
          g.frame (toLower n.le_succ x x.1) t :=
  congrFun (indicator_of_mem (s := mapSet g ∩ {x | x.2.2 ∈ face i (n + 1)}) ⟨hx, hi⟩ fun x t =>
    b.frame i (Fin.last n) (Fin.le_last i)
      (toLower n.le_succ x (g.ψ (toLower n.le_succ x x.1))) t *
        g.frame (toLower n.le_succ x x.1) t) t

/-- The last stratum given by a map to the stratum before. -/
def ofMap : TopStratum b where
  fibre := D
  U := mapSet g
  link := mapLink g
  frame := mapFrame g
  subset x hx := ⟨hx.1, hx.2.1.1⟩
  generic x hx hu := ⟨hx, ⟨fun k => Ioc_subset_Icc_self (hu k), fun h => absurd h (lt_irrefl _)⟩,
    fun ⟨k, hk⟩ => absurd hk (hu k).1.ne'⟩
  isFramedMap := isFramedMap_mapLink g
  trans i j h x hx hi hj := by
    have hy := g.isFramedMap.mapsTo _ ((mem_mapSet g hj).1 hx)
    have H := b.trans i j (Fin.last n) h (Fin.le_last j) _ hy.2 (lower_mem_face n.le_succ hi)
      (lower_mem_face n.le_succ hj)
    simp only [mapLink_of_mem g hx hi, mapLink_of_mem g hx hj, mapFrame_of_mem g hx hi,
      mapFrame_of_mem g hx hj, ← mul_assoc]
    exact ⟨H.1, fun t => congrArg (· * _) (H.2 t)⟩

end TopStratum

/-- The point of the face towards the stratum before the last one with given coordinates over this
stratum. -/
def onFace (s : (P.prod (cube n)).Point) : (P.prod (cube (n + 1))).Point :=
  (s.1, fun k => if h : (k : ℕ) < n then s.2 ⟨k, h⟩ else 0)

/-- The point depends smoothly on the coordinates. -/
theorem isSmooth_onFace :
    IsSmooth (P := P.prod (cube n)) (Q := P.prod (cube (n + 1))) onFace := by
  have h : ∀ k : Fin (n + 1), ContDiff ℝ ∞ fun v : P.Vec × (Fin n → ℝ) =>
      if h : (k : ℕ) < n then v.2 ⟨k, h⟩ else 0 := fun k => by
    split_ifs with h
    exacts [(contDiff_apply ℝ ℝ (⟨k, h⟩ : Fin n)).comp contDiff_snd, contDiff_const]
  exact (isSmooth_fst (Q := cube n)).prodMk (contDiff_pi.2 h)

/-- The coordinates of the point. -/
theorem lower_onFace (s : (P.prod (cube n)).Point) : lower n.le_succ (onFace s).2 = s.2 :=
  funext fun k => dif_pos k.2

/-- The point lies on the face if its coordinates lie in the cube. -/
theorem onFace_mem {s : (P.prod (cube n)).Point} :
    (onFace s).2 ∈ face n (n + 1) ↔ s.2 ∈ face n n := by
  refine ⟨fun h => lower_onFace s ▸ lower_mem_face n.le_succ h, fun h => ⟨fun k => ?_,
    fun _ => dif_neg (lt_irrefl _)⟩⟩
  by_cases hk : (k : ℕ) < n
  · simp only [onFace, hk, dite_true]
    exact h.1 _
  · simp only [onFace, hk, dite_false]
    exact ⟨le_rfl, zero_le_one⟩

namespace TopStratum
variable {b : SimplexBundle P n} (d : TopStratum b)

/-- The link map of the last stratum to the one before. -/
def lastMap : b.LastMap d.fibre where
  U := {x | (x.1, onFace x.2) ∈ d.U ∧ (onFace x.2).2 ∈ face n (n + 1)}
  ψ x := d.link (Fin.last n) (x.1, onFace x.2)
  frame x := d.frame (Fin.last n) (x.1, onFace x.2)
  isFramedMap := by
    have H := Map.isFramedMap_pull ⟨_, _, _, d.isFramedMap (Fin.last n)⟩ (isSmooth_onFace (P := P))
    have e₁ : (resolved d.fibre {x : (P.prod (cube (n + 1))).Space |
        x.2.2 ∈ face n (n + 1)}).pull onFace =
          resolved d.fibre {x : (P.prod (cube n)).Space | x.2.2 ∈ face n n} :=
      Region.ext (Set.ext fun x => and_congr_right fun _ => onFace_mem) rfl rfl
    have e₂ : ((resolved (b.fibre (Fin.last n)) (b.U (Fin.last n))).pull
        (Prod.map id (lower n.le_succ))).pull onFace =
          resolved (b.fibre (Fin.last n)) (b.U (Fin.last n)) :=
      Region.ext (Set.ext fun x => and_congr_right fun _ => iff_of_eq
        (congrArg (fun u => (x.1, x.2.1, u) ∈ b.U (Fin.last n)) (lower_onFace x.2))) rfl rfl
    exact e₁ ▸ e₂ ▸ H

end TopStratum

namespace SimplexBundle

variable {b : SimplexBundle P n} {D : Region P}

/-- The open part of a framed map over the cube that leads to the resolution of the last stratum. -/
def cutSet (b : SimplexBundle P n) {R K : Region (P.prod (cube n))} (f : Map R K) :
    Set (P.prod (cube n)).Space :=
  {x | x.2.2 ∈ face n n ∧ x ∈ f.U ∧ (f.ψ x, x.2) ∈ b.U (Fin.last n)}

/-- The map to the last stratum given by a framed map to a larger region over the cube. -/
def cutMap {R K : Region (P.prod (cube n))} (f : Map R K)
    (hR : ∀ x : (P.prod (cube n)).Space, x.2.2 ∈ face n n →
      (x ∈ R.space ↔ (x.1, x.2.1) ∈ D.space))
    (hK : ∀ x ∈ K.space, (x.1, x.2.1) ∈ (b.fibre (Fin.last n)).space)
    (hU : b.U (Fin.last n) ⊆ K.space) (hRw : (D.pull Prod.fst).wall = R.wall)
    (hRb : (D.pull Prod.fst).box = R.box)
    (hKw : ((b.fibre (Fin.last n)).pull Prod.fst).wall = K.wall)
    (hKb : ((b.fibre (Fin.last n)).pull Prod.fst).box = K.box) : b.LastMap D where
  U := b.cutSet f
  ψ := (b.cutSet f).indicator f.ψ
  frame := (b.cutSet f).indicator f.frame
  isFramedMap := by
    obtain ⟨O, hO, hUO⟩ := b.exists_isOpen (Fin.last n)
    exact f.isFramedMap.restrictTo (S := {s | s.2 ∈ face n n})
      ((isClosed_face _ _).preimage continuous_snd) hO
      (fun x => and_congr_right fun hx => and_congr_right fun hx' => ⟨fun h => (hUO.le h).1,
        fun h => hUO.ge ⟨h, hK _ (f.isFramedMap.mapsTo _ hx'), hx.1⟩⟩)
      (fun x => ⟨fun hx => ⟨hx.2, (hR x hx.2).2 hx.1⟩, fun hx => ⟨(hR x hx.1).1 hx.2, hx.1⟩⟩)
      (fun x hx => ⟨hU hx.2, (hUO.le hx.2).1⟩)
      (fun x hx hS => ⟨hK x hx.1, hUO.ge ⟨hx.2, hK x hx.1, hS.1⟩⟩) hRw hRb hKw hKb

/-- A map to the last stratum that has moved to its value at the last vertex. -/
def slideMap (g : b.LastMap D) {κ : P.Point → ℝ} (hκ : IsSmooth (Q := line) κ) (h₀ : ∀ s, 0 ≤ κ s)
    (h₁ : ∀ s, κ s ≤ 1) : b.LastMap D :=
  cutMap (g.pull (toVertex κ) (isSmooth_toVertex hκ n))
    (fun _ hx => and_iff_left ⟨Region.toVertex_mem h₀ h₁ hx.1, fun h => absurd h (lt_irrefl _)⟩)
    (fun _ hx => hx.1) (fun x hx => ⟨(b.subset _ x hx).1, b.toVertex_mem h₀ h₁ hx⟩) rfl rfl rfl rfl

/-- The map to the last stratum that is the same over the whole cube. -/
def constMap {K : Region P} (f : Map D K) (h : b.fibre (Fin.last n) = K := by rfl) : b.LastMap D :=
  cutMap (f.pull (P := P.prod (cube n)) Prod.fst isSmooth_fst) (fun _ _ => Iff.rfl)
    (fun _ hx => h ▸ hx) (fun x hx => h ▸ (b.subset _ x hx).1) rfl rfl (h ▸ rfl) (h ▸ rfl)

/-- The value of a map to the last stratum at the last vertex. -/
def cornerMap (g : b.LastMap D) : Map D (b.fibre (Fin.last n)) where
  U := {x | (x.1, x.2, 1) ∈ g.U}
  ψ x := g.ψ (x.1, x.2, 1)
  frame x := g.frame (x.1, x.2, 1)
  isFramedMap := by
    have h : IsSmooth (P := P) (Q := P.prod (cube n)) fun s => (s, 1) :=
      P.contDiff_vec_retract.prodMk contDiff_const
    have hone : ∀ k : Fin n, (1 : Fin n → ℝ) k ∈ Ioc 0 1 := fun _ => ⟨zero_lt_one, le_rfl⟩
    have e₁ : (resolved D {x : (P.prod (cube n)).Space | x.2.2 ∈ face n n}).pull
        (fun s : P.Point => (s, 1)) = D :=
      Region.ext (inter_eq_left.2 fun x _ => ⟨fun k => Ioc_subset_Icc_self (hone k),
        fun h => absurd h (lt_irrefl _)⟩) rfl rfl
    have e₂ : (resolved (b.fibre (Fin.last n)) (b.U (Fin.last n))).pull
        (fun s : P.Point => (s, 1)) = b.fibre (Fin.last n) :=
      Region.ext (inter_eq_left.2 fun x hx => b.generic _ _ hx hone) rfl rfl
    have H := Map.isFramedMap_pull g h
    rw [e₁, e₂] at H
    exact H

/-- At time zero nothing has moved. -/
theorem slideMap_zero (g : b.LastMap D) {κ : P.Point → ℝ} (hκ : IsSmooth (Q := line) κ)
    (h₀ : ∀ s, 0 ≤ κ s) (h₁ : ∀ s, κ s ≤ 1) (h : ∀ s, κ s = 0) : slideMap g hκ h₀ h₁ = g := by
  have e : toVertex κ = (id : (P.prod (cube n)).Point → _) := funext fun s =>
    Prod.ext rfl (funext fun k => by simp [toVertex, h])
  have hU : (slideMap g hκ h₀ h₁).U = g.U := Set.ext fun x => by
    simp only [slideMap, cutMap, cutSet, Map.pull, e]
    exact ⟨fun hx => hx.2.1, fun hx => ⟨(g.subset hx).2, hx, (g.isFramedMap.mapsTo x hx).2⟩⟩
  refine Map.ext_of_mem hU
    (fun x hx => (indicator_of_mem (s := (slideMap g hκ h₀ h₁).U) hx _).trans ?_)
    fun x hx t => (congrFun (indicator_of_mem (s := (slideMap g hκ h₀ h₁).U) hx _) t).trans ?_
  · exact congrArg (fun f => g.ψ (x.1, f x.2)) e
  · exact congrArg (fun f => g.frame (x.1, f x.2) t) e

/-- At time one the map is the same over the whole cube. -/
theorem slideMap_one (g : b.LastMap D) {κ : P.Point → ℝ} (hκ : IsSmooth (Q := line) κ)
    (h₀ : ∀ s, 0 ≤ κ s) (h₁ : ∀ s, κ s ≤ 1) (h : ∀ s, κ s = 1) :
    slideMap g hκ h₀ h₁ = constMap (cornerMap g) := by
  have e : toVertex κ = (fun s => (s.1, 1) : (P.prod (cube n)).Point → _) := funext fun s =>
    Prod.ext rfl (funext fun k => show (1 - κ s.1) * s.2 k + κ s.1 = 1 by rw [h]; ring)
  refine Map.ext ?_ ?_ ?_ <;>
  · simp only [slideMap, constMap, cutMap, cutSet, Map.pull, e]
    rfl

/-- The extension of a bundle by a framed map to its last fibre. -/
def extendConst (b : SimplexBundle P n) {K : Region P} (f : Map D K)
    (h : b.fibre (Fin.last n) = K := by rfl) : SimplexBundle P (n + 1) :=
  b.extend (.ofMap (constMap f h))

/-- Extensions are natural in the parameters. -/
theorem pull_extendConst (b : SimplexBundle P n) {K : Region P} (f : Map D K)
    (h : b.fibre (Fin.last n) = K) (g : Q.Point → P.Point) (hg : IsSmooth g) :
    (b.extendConst f h).pull g hg =
      (b.pull g hg).extendConst (f.pull g hg) (congrArg (fun R => R.pull g) h) :=
  pull_extend _ g hg

/-- The framed map of the fibres over the last two vertices that is the link map between their
strata at the last vertex. -/
def corner (b : SimplexBundle P (n + 1)) :
    Map (b.fibre (Fin.last (n + 1))) (b.fibre (Fin.last n).castSucc) :=
  cornerMap b.top.lastMap

/-- This map is natural in the parameters. -/
theorem pull_corner (b : SimplexBundle P (n + 1)) (g : Q.Point → P.Point) (hg : IsSmooth g) :
    b.corner.pull g hg = (b.pull g hg).corner :=
  rfl

end SimplexBundle

end HigherFusion.Region

end
