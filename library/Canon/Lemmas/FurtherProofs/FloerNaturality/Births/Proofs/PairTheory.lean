/-
The topology of pairs of handlebodies under diffeomorphisms, surgery and exchanges.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BasedSurface

/-!
# Theories of pairs of handlebodies

Two handlebodies `V`, `X` with a common boundary form a pair, which may carry a label. Based
diffeomorphisms carry pairs along. For a circle `c` with a dual circle `e` the pair `(V, X)` of the
capped surface gives the pairs `(V + c, X + c)` and `(V + c, X + e)`. Some pairs `(V, X)`, `(V, Y)`
are joined by an exchange of circles for dual ones.

## Main definitions

* `FurtherProofs.FloerNaturality.PairTheory`.
-/

noncomputable section

open Set Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- A theory of labelled pairs of handlebodies. -/
structure PairTheory where
  /-- The labelled pairs of handlebodies with boundary `F`. -/
  Pair : BasedSurface → Type
  /-- The first handlebody. -/
  lower {F : BasedSurface} : Pair F → Body F
  /-- The second handlebody. -/
  upper {F : BasedSurface} : Pair F → Body F
  exists_system {F : BasedSurface} (P : Pair F) :
    ∃ (n : ℕ) (a : Fin n → SimpleClosedCurve (𝓡 2) F), (upper P).IsOfSystem a
  /-- The image of a pair. -/
  move {F F' : BasedSurface} (g : Diffeo F F') : Pair F → Pair F'
  lower_move {F F' : BasedSurface} (g : Diffeo F F') (P : Pair F) :
    lower (move g P) = (lower P).map g.loops
  upper_move {F F' : BasedSurface} (g : Diffeo F F') (P : Pair F) :
    upper (move g P) = (upper P).map g.loops
  move_trans {F F' F'' : BasedSurface} (g : Diffeo F F') (g' : Diffeo F' F'') (P : Pair F) :
    move (g.trans g') P = move g' (move g P)
  move_of_isTrivial {F : BasedSurface} (g : Diffeo F F) (hg : g.IsTrivial) (P : Pair F) :
    move g P = P
  /-- The pair `(V + c, X + c)`. -/
  sum {F : BasedSurface} (K : Cut F) : Pair K.base → Pair F
  /-- The pair `(V + c, X + e)`. -/
  bend {F : BasedSurface} (K : Cut F) (e : K.Dual) : Pair K.base → Pair F
  adds_lower_sum {F : BasedSurface} (K : Cut F) (P : Pair K.base) :
    K.Adds (lower P) K.curve K.curve.range (lower (sum K P))
  adds_upper_sum {F : BasedSurface} (K : Cut F) (P : Pair K.base) :
    K.Adds (upper P) K.curve K.curve.range (upper (sum K P))
  lower_bend {F : BasedSurface} (K : Cut F) (e : K.Dual) (P : Pair K.base) :
    lower (bend K e P) = lower (sum K P)
  adds_upper_bend {F : BasedSurface} (K : Cut F) (e : K.Dual) (P : Pair K.base) :
    K.Adds (upper P) e.curve (K.curve.range ∪ e.curve.range) (upper (bend K e P))
  bend_congr {F : BasedSurface} (K : Cut F) (e e' : K.Dual) (P : Pair K.base)
    (h : upper (bend K e P) = upper (bend K e' P)) : bend K e P = bend K e' P
  move_sum {F F' : BasedSurface} {K : Cut F} {K' : Cut F'} {g : Diffeo F F'}
    {h : Diffeo K.base K'.base} (hK : K.Induces K' g h) (P : Pair K.base) :
    move g (sum K P) = sum K' (move h P)
  move_bend {F F' : BasedSurface} {K : Cut F} {K' : Cut F'} {g : Diffeo F F'}
    {h : Diffeo K.base K'.base} (hK : K.Induces K' g h) {e : K.Dual} {e' : K'.Dual}
    (he : g '' e.curve.range = e'.curve.range) (P : Pair K.base) :
    move g (bend K e P) = bend K' e' (move h P)
  sum_sum {F : BasedSurface} {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
    {h : Diffeo L'.base L.base} (hK : K.IsSquare K' L' L h) (P : Pair L'.base) :
    sum K (sum L' P) = sum K' (sum L (move h P))
  bend_sum {F : BasedSurface} {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
    {h : Diffeo L'.base L.base} (hK : K.IsSquare K' L' L h) {e : K.Dual} {d : L.Dual}
    (he : e.IsCarried d) (P : Pair L'.base) :
    bend K e (sum L' P) = sum K' (bend L d (move h P))
  bend_bend {F : BasedSurface} {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
    {h : Diffeo L'.base L.base} (hK : K.IsSquare K' L' L h) {e : K.Dual} {e' : K'.Dual}
    {d : L.Dual} {d' : L'.Dual} (he : e.IsCarried d) (he' : e'.IsCarried d')
    (hd : Disjoint e.curve.range e'.curve.range) (P : Pair L'.base) :
    bend K e (bend L' d' P) = bend K' e' (bend L d (move h P))
  /-- The second pair has the same first handlebody, and its second one comes from that of the first
  pair by exchanges of circles for dual ones. -/
  Exchange {F : BasedSurface} : Pair F → Pair F → Prop
  exchange_refl {F : BasedSurface} (P : Pair F) : Exchange P P
  exchange_move {F F' : BasedSurface} (g : Diffeo F F') {P Q : Pair F} (h : Exchange P Q) :
    Exchange (move g P) (move g Q)
  exchange_sum {F : BasedSurface} (K : Cut F) {P Q : Pair K.base} (h : Exchange P Q) :
    Exchange (sum K P) (sum K Q)
  exchange_bend {F : BasedSurface} (K : Cut F) (e : K.Dual) {P Q : Pair K.base}
    (h : Exchange P Q) : Exchange (bend K e P) (bend K e Q)
  exchange_bend_sum {F : BasedSurface} (K : Cut F) (e : K.Dual) {P Q : Pair K.base}
    (h : Exchange P Q) : Exchange (bend K e P) (sum K Q)

end FurtherProofs.FloerNaturality

end
