import Canon.Lemmas.HigherFusion.Ribbon.Strata.DirectionSlide

/-!
# Bundles over the simplex slide to bundles of chains of framed maps

Every solidly framed constructible bundle over the simplex slides to one whose link maps are the
same at all points of the simplex, naturally in families.  First the link maps of the last stratum
slide to maps that factor through the one to the stratum before, then this one slides to its value
at the last vertex, and then the last face slides.

## Main definitions

* `HigherFusion.Region.Operation n`: the natural operations on families of bundles over the
  `n`-simplex.
* `HigherFusion.Region.OperationSlide S T`: the natural homotopies of operations.
* `HigherFusion.Region.Operation.straighten n`: the operation that replaces all link maps by their
  values at the vertices.

## Main results

* `HigherFusion.Region.Operation.isHomotopic_straighten`
-/

open Set

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (line IsSmooth)

variable {P Q : ParameterSpace} {n : ℕ}

/-- A smooth function of the parameters with values in the unit interval. -/
@[ext]
structure Progress (P : ParameterSpace) where
  /-- The function. -/
  time : P.Point → ℝ
  isSmooth : IsSmooth (Q := line) time
  mem : ∀ s, time s ∈ Icc 0 1

/-- The function over the parameters `Q` given by one over `P`. -/
def Progress.pull (κ : Progress P) (g : Q.Point → P.Point) (hg : IsSmooth g) : Progress Q where
  time s := κ.time (g s)
  isSmooth := κ.isSmooth.comp hg
  mem s := κ.mem (g s)

/-- The natural operations on families of bundles over the `n`-simplex that keep the fibres. -/
structure Operation (n : ℕ) where
  /-- The new bundle. -/
  obj : ∀ {P : ParameterSpace}, SimplexBundle P n → SimplexBundle P n
  fibre : ∀ {P : ParameterSpace} (b : SimplexBundle P n), (obj b).fibre = b.fibre
  pull : ∀ {P Q : ParameterSpace} (b : SimplexBundle P n) (g : Q.Point → P.Point) (hg : IsSmooth g),
    (obj b).pull g hg = obj (b.pull g hg)

/-- The natural homotopies of operations. -/
structure OperationSlide (S T : Operation n) where
  /-- The new bundle at a time that depends on the parameters. -/
  obj : ∀ {P : ParameterSpace}, Progress P → SimplexBundle P n → SimplexBundle P n
  fibre : ∀ {P : ParameterSpace} (κ : Progress P) (b : SimplexBundle P n),
    (obj κ b).fibre = b.fibre
  pull : ∀ {P Q : ParameterSpace} (κ : Progress P) (b : SimplexBundle P n) (g : Q.Point → P.Point)
    (hg : IsSmooth g), (obj κ b).pull g hg = obj (κ.pull g hg) (b.pull g hg)
  zero : ∀ {P : ParameterSpace} (κ : Progress P) (b : SimplexBundle P n), (∀ s, κ.time s = 0) →
    obj κ b = S.obj b
  one : ∀ {P : ParameterSpace} (κ : Progress P) (b : SimplexBundle P n), (∀ s, κ.time s = 1) →
    obj κ b = T.obj b

/-- The fibres of an extension. -/
theorem SimplexBundle.fibre_extend (b : SimplexBundle P (n + 1)) {c : SimplexBundle P n}
    (d : TopStratum c) (hc : c.fibre = b.init.fibre) (hd : d.fibre = b.fibre (Fin.last _)) :
    (c.extend d).fibre = b.fibre :=
  funext <| Fin.lastCases ((dif_neg (lt_irrefl _)).trans hd) fun j =>
    (dif_pos j.2).trans (congrFun hc j)

/-- Extensions of equal bundles are equal. -/
theorem SimplexBundle.extendConst_congr {b c : SimplexBundle P n} (h : b = c) {D K : Region P}
    (f : Map D K) (hb : b.fibre (Fin.last n) = K) :
    b.extendConst f hb = c.extendConst f (h ▸ hb) := by
  subst h
  rfl

namespace Operation

/-- The identity. -/
def id (n : ℕ) : Operation n where
  obj b := b
  fibre _ := rfl
  pull _ _ _ := rfl

/-- The operation on bundles over the `(n + 1)`-simplex that replaces the link maps of the last
stratum by their values at the vertices, and operates on the last face. -/
def extend (T : Operation n) : Operation (n + 1) where
  obj b := (T.obj b.init).extendConst b.corner (congrFun (T.fibre b.init) (Fin.last n))
  fibre b := b.fibre_extend _ (T.fibre b.init) rfl
  pull b g hg := (SimplexBundle.pull_extendConst _ _ _ g hg).trans
    (SimplexBundle.extendConst_congr (T.pull b.init g hg) _ _)

/-- The operation that replaces all link maps by their values at the vertices. -/
def straighten : (n : ℕ) → Operation n
  | 0 => id 0
  | n + 1 => (straighten n).extend

/-- Homotopies of operations extend. -/
def _root_.HigherFusion.Region.OperationSlide.extend {S T : Operation n} (H : OperationSlide S T) :
    OperationSlide S.extend T.extend where
  obj κ b := (H.obj κ b.init).extendConst b.corner (congrFun (H.fibre κ b.init) (Fin.last n))
  fibre κ b := b.fibre_extend _ (H.fibre κ b.init) rfl
  pull κ b g hg := (SimplexBundle.pull_extendConst _ _ _ g hg).trans
    (SimplexBundle.extendConst_congr (H.pull κ b.init g hg) _ _)
  zero κ b h := SimplexBundle.extendConst_congr (H.zero κ b.init h) _ _
  one κ b h := SimplexBundle.extendConst_congr (H.one κ b.init h) _ _

/-- The operation that makes the link maps of the last stratum factor through the one to the stratum
before. -/
def factor (n : ℕ) : Operation (n + 1) where
  obj b := b.init.extend (.ofMap b.top.lastMap)
  fibre b := b.fibre_extend _ rfl rfl
  pull _ g hg := SimplexBundle.pull_extend _ g hg

/-- The last direction slides. -/
def slideDirection (n : ℕ) : OperationSlide (id (n + 1)) (factor n) where
  obj κ b := b.init.extend (b.top.slide κ.isSmooth κ.mem)
  fibre _ b := b.fibre_extend _ rfl rfl
  pull _ _ g hg := SimplexBundle.pull_extend _ g hg
  zero κ b h := (congrArg b.init.extend (b.top.slide_zero κ.isSmooth κ.mem h)).trans
    b.extend_init_top
  one κ b h := congrArg b.init.extend (b.top.slide_one κ.isSmooth κ.mem h)

/-- The link map of the last stratum to the one before slides to its value at the last vertex. -/
def slideLast (n : ℕ) : OperationSlide (factor n) (id n).extend where
  obj κ b := b.init.extend (.ofMap (SimplexBundle.slideMap b.top.lastMap κ.isSmooth
    (fun s => (κ.mem s).1) fun s => (κ.mem s).2))
  fibre _ b := b.fibre_extend _ rfl rfl
  pull _ _ g hg := SimplexBundle.pull_extend _ g hg
  zero κ b h := congrArg (fun f => b.init.extend (.ofMap f))
    (SimplexBundle.slideMap_zero _ κ.isSmooth _ _ h)
  one κ b h := congrArg (fun f => b.init.extend (.ofMap f))
    (SimplexBundle.slideMap_one _ κ.isSmooth _ _ h)

/-- Operations are homotopic if homotopies join them. -/
def IsHomotopic (S T : Operation n) : Prop :=
  Relation.EqvGen (fun S T => Nonempty (OperationSlide S T)) S T

/-- **The link maps slide to their values at the vertices.** -/
theorem isHomotopic_straighten : ∀ n, IsHomotopic (id n) (straighten n)
  | 0 => .refl _
  | n + 1 => by
    have h : ∀ {S T : Operation n}, IsHomotopic S T → IsHomotopic S.extend T.extend := fun h => by
      induction h with
      | rel S T h => exact .rel _ _ (h.map OperationSlide.extend)
      | refl S => exact .refl _
      | symm S T _ h => exact h.symm
      | trans S T U _ _ h h' => exact h.trans _ _ _ h'
    exact .trans _ _ _ (.rel _ _ ⟨slideDirection n⟩)
      (.trans _ _ _ (.rel _ _ ⟨slideLast n⟩) (h (isHomotopic_straighten n)))

end Operation

end HigherFusion.Region

end
