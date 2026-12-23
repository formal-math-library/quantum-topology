/-
Data of the scan of the diagram with 38 crossings, part 11.
-/
import Canon.Lemmas.Khovanov.ColourScan.Decode
import Canon.Lemmas.Knot.KnightMoveScan.Data10

/-!
# Data of the scan of the counterexample, part 11

Stages and steps of the scan of `Knot.knightMoveDiagram`, written as numbers: data of the
steps 25 to 25 and of the stages after them.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan KhovanovB.ColourCycle

set_option maxRecDepth 20000

/-- The step that scans crossing 25. -/
noncomputable def step25 : Step where
  points := [49, 50, 51]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xb99b264c9886])) (.tip ([0x6d9b264c9886]))) (.fork (.tip
    ([0x6d9ae64c9886])) (.tip ([0xb99b264c9886])))) (.fork (.fork (.tip ([0x6d9aa64c9886])) (.tip
    ([0xa99b264c9886]))) (.fork (.tip ([0xa19b264c9886])) (.tip ([0xb99b264c9886]))))) (.fork (.fork
    (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x6d9b264c9886]))) (.fork (.tip ([0x6d99b64c9886]))
    (.tip ([0x759b264c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x6d9ae64c9886])))
    (.tip ([0x6d9b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d99b64c9886])) (.tip
    ([0x6d9ae64c9886]))) (.fork (.tip ([0x6d99b64c9886])) (.tip ([0x759a864c9886])))) (.fork (.fork
    (.tip ([0x6d9b264c9886])) (.tip ([0xb99b264c9886]))) (.fork (.tip ([0x6d9a864c9886])) (.tip
    ([0x759b264c9886]))))) (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xa19ae64c9886])))
    (.fork (.tip ([0x7599d64c9886])) (.tip ([0x759b264c9886])))) (.fork (.fork (.tip
    ([0x6d9a864c9886])) (.tip ([0x6d9a864c9886]))) (.tip ([0x7599d64c9886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0x759b264c9886]))) (.fork (.tip
    ([0xa19b264c9886])) (.tip ([0xb99b264c9886])))) (.fork (.fork (.tip ([0x6d9aa64c9886])) (.tip
    ([0x6d9aa64c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xa19b264c9886]))))) (.fork (.fork
    (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xb99b264c9886]))) (.fork (.tip ([0x6d9b264c9886]))
    (.tip ([0xa99b264c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xb99b264c9886])))
    (.tip ([0x6d9b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0xb99b264c9886]))) (.fork (.tip ([0xb99ae64c9886])) (.tip ([0x759a864c9886])))) (.fork (.fork
    (.tip ([0xb99ae64c9886])) (.tip ([0xb99b264c9886]))) (.fork (.tip ([0xb99ae64c9886])) (.tip
    ([0x759b264c9886]))))) (.fork (.fork (.fork (.tip ([0xb99b264c9886])) (.tip ([0x6d9b264c9886])))
    (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xa99aa64c9886])))) (.fork (.fork (.tip
    ([0xb99b264c9886])) (.tip ([0xa99b264c9886]))) (.tip ([0x6d9b264c9886]))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0xb99b264c9886])) (.tip ([0xb99ae64c9886]))) (.fork (.tip
    ([0x759aa64c9886])) (.tip ([0xb99ae64c9886])))) (.fork (.fork (.tip ([0x6d99d64c9886])) (.tip
    ([0x6d9b264c9886]))) (.fork (.tip ([0xb99b264c9886])) (.tip ([0xa99b264c9886]))))) (.fork (.fork
    (.fork (.tip ([0x759b264c9886])) (.tip ([0xb99b264c9886]))) (.fork (.tip ([0x6d9b264c9886]))
    (.tip ([0x759b264c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x759a864c9886])))
    (.tip ([0x759b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x6d9ae64c9886]))) (.fork (.tip ([0xb99ae64c9886])) (.tip ([0xa19b264c9886])))) (.fork (.fork
    (.tip ([0xb99ae64c9886])) (.tip ([0xa99a864c9886]))) (.fork (.tip ([0x6d9ae64c9886])) (.tip
    ([0x759aa64c9886]))))) (.fork (.fork (.fork (.tip ([0xb99ae64c9886])) (.tip ([0x6d9ae64c9886])))
    (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xa99aa64c9886])))) (.fork (.fork (.tip
    ([0x6d9b264c9886])) (.tip ([0xb99ae64c9886]))) (.tip ([0x6d9b264c9886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0x6d9b264c9886]))) (.fork (.tip
    ([0xa19ae64c9886])) (.tip ([0x759ae64c9886])))) (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip
    ([0xb99ae64c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xa99b264c9886]))))) (.fork (.fork
    (.fork (.tip ([0x759b264c9886])) (.tip ([0x7599d64c9886]))) (.fork (.tip ([0x6d9b264c9886]))
    (.tip ([0xa99b264c9886])))) (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xa19b264c9886])))
    (.tip ([0x6d9b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0xb99ae64c9886]))) (.fork (.tip ([0xb99ae64c9886])) (.tip ([0xa99b264c9886])))) (.fork (.fork
    (.tip ([0x759b264c9886])) (.tip ([0xa19a864c9886]))) (.tip ([0x6d9b264c9886])))) (.fork (.fork
    (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xb99b264c9886]))) (.fork (.tip ([0x6d99d64c9886]))
    (.tip ([0x6d9b264c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xb99b264c9886])))
    (.tip ([0x6d9ae64c9886])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6d99b64c9886])) (.tip ([0x6d9b264c9886]))) (.fork (.tip ([0x6d9ae64c9886])) (.tip
    ([0x6d9a864c9886])))) (.fork (.fork (.tip ([0x6d9aa64c9886])) (.tip ([0xa19b264c9886]))) (.fork
    (.tip ([0xa19b264c9886])) (.tip ([0xb99b264c9886]))))) (.fork (.fork (.fork (.tip
    ([0x6d9b264c9886])) (.tip ([0xa19b264c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x759b264c9886])))) (.fork (.fork (.tip ([0xb99b264c9886])) (.tip ([0x6d9aa64c9886]))) (.tip
    ([0xa19b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x6d9a864c9886]))) (.fork (.tip ([0x7599d64c9886])) (.tip ([0xb99b264c9886])))) (.fork (.fork
    (.tip ([0x6d9ae64c9886])) (.tip ([0xb99b264c9886]))) (.fork (.tip ([0x6d9ae64c9886])) (.tip
    ([0x759b264c9886]))))) (.fork (.fork (.fork (.tip ([0x6d99b64c9886])) (.tip ([0xa19ae64c9886])))
    (.fork (.tip ([0x759b264c9886])) (.tip ([0x759b264c9886])))) (.fork (.fork (.tip
    ([0x6d9b264c9886])) (.tip ([0x6d9aa64c9886]))) (.tip ([0x6d99b64c9886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x759b264c9886])) (.tip ([0x6d99d64c9886]))) (.fork (.tip
    ([0xb99b264c9886])) (.tip ([0x6d9b264c9886])))) (.fork (.fork (.tip ([0xa99b264c9886])) (.tip
    ([0x6d9a864c9886]))) (.fork (.tip ([0xa99b264c9886])) (.tip ([0xa19b264c9886]))))) (.fork (.fork
    (.fork (.tip ([0xa99ae64c9886])) (.tip ([0x7599d64c9886]))) (.fork (.tip ([0x6d9ae64c9886]))
    (.tip ([0xa99b264c9886])))) (.fork (.fork (.tip ([0xb99ae64c9886])) (.tip ([0xb99b264c9886])))
    (.tip ([0x6d9b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0xa19a864c9886]))) (.fork (.tip ([0xa19b264c9886])) (.tip ([0xa99b264c9886])))) (.fork (.fork
    (.tip ([0xb99ae64c9886])) (.tip ([0xb99b264c9886]))) (.tip ([0x6d9ae64c9886])))) (.fork (.fork
    (.fork (.tip ([0x6d99d64c9886])) (.tip ([0x6d9b264c9886]))) (.fork (.tip ([0x6d9b264c9886]))
    (.tip ([0xb99b264c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xb99b264c9886])))
    (.tip ([0x6d9ae64c9886]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6d9b264c9886])) (.tip ([0x7599d64c9886]))) (.fork (.tip ([0xb99b264c9886])) (.tip
    ([0xb99b264c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x6d9b264c9886]))) (.fork
    (.tip ([0xb99b264c9886])) (.tip ([0xa99b264c9886]))))) (.fork (.fork (.fork (.tip
    ([0xa99b264c9886])) (.tip ([0xa19b264c9886]))) (.fork (.tip ([0x6d9ae64c9886])) (.tip
    ([0x759b264c9886])))) (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xb99ae64c9886]))) (.tip
    ([0x6d99b64c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0xa19a864c9886]))) (.fork (.tip ([0xb99ae64c9886])) (.tip ([0xa19b264c9886])))) (.fork (.fork
    (.tip ([0xa19a864c9886])) (.tip ([0xb99b264c9886]))) (.fork (.tip ([0x6d9aa64c9886])) (.tip
    ([0x759b264c9886]))))) (.fork (.fork (.fork (.tip ([0x7599d64c9886])) (.tip ([0x6d9ae64c9886])))
    (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xa99aa64c9886])))) (.fork (.fork (.tip
    ([0x6d9b264c9886])) (.tip ([0xb99b264c9886]))) (.tip ([0x6d99b64c9886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x6d9ae64c9886]))) (.fork (.tip
    ([0xb99ae64c9886])) (.tip ([0xb99b264c9886])))) (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip
    ([0xb99b264c9886]))) (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0x759b264c9886]))))) (.fork (.fork
    (.fork (.tip ([0x6d99b64c9886])) (.tip ([0xb99ae64c9886]))) (.fork (.tip ([0x6d9b264c9886]))
    (.tip ([0xa19b264c9886])))) (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0x6d9ae64c9886])))
    (.tip ([0x6d9b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d99d64c9886])) (.tip
    ([0x6d9b264c9886]))) (.fork (.tip ([0xa99ae64c9886])) (.tip ([0x759b264c9886])))) (.fork (.fork
    (.tip ([0x6d9b264c9886])) (.tip ([0xb99ae64c9886]))) (.tip ([0x6d9b264c9886])))) (.fork (.fork
    (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xb99b264c9886]))) (.fork (.tip ([0x6d99d64c9886]))
    (.tip ([0x6d9b264c9886])))) (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xa19a864c9886])))
    (.tip ([0x6d9b264c9886]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6d99b64c9886])) (.tip ([0x6d9ae64c9886]))) (.fork (.tip ([0x6d9ae64c9886])) (.tip
    ([0x6d9a864c9886])))) (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xb99b264c9886]))) (.fork
    (.tip ([0xa19b264c9886])) (.tip ([0xa99b264c9886]))))) (.fork (.fork (.fork (.tip
    ([0x6d9b264c9886])) (.tip ([0x6d99b64c9886]))) (.fork (.tip ([0xb99b264c9886])) (.tip
    ([0x759ae64c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x6d9ae64c9886]))) (.tip
    ([0x6d9ae64c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x6d9ae64c9886]))) (.fork (.tip ([0xb99ae64c9886])) (.tip ([0x759ae64c9886])))) (.fork (.fork
    (.tip ([0x6d9aa64c9886])) (.tip ([0xa19b264c9886]))) (.fork (.tip ([0x6d9ae64c9886])) (.tip
    ([0x759b264c9886]))))) (.fork (.fork (.fork (.tip ([0xb99b264c9886])) (.tip ([0xa19b264c9886])))
    (.fork (.tip ([0xb99b264c9886])) (.tip ([0x759b264c9886])))) (.fork (.fork (.tip
    ([0x6d9ae64c9886])) (.tip ([0x6d9b264c9886]))) (.tip ([0x7599d64c9886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x6d99d64c9886]))) (.fork (.tip
    ([0xa19b264c9886])) (.tip ([0xb99b264c9886])))) (.fork (.fork (.tip ([0xa99b264c9886])) (.tip
    ([0x6d9ae64c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xb99b264c9886]))))) (.fork (.fork
    (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x7599d64c9886]))) (.fork (.tip ([0x6d9b264c9886]))
    (.tip ([0xa99b264c9886])))) (.fork (.fork (.tip ([0x6d9a864c9886])) (.tip ([0xa99b264c9886])))
    (.tip ([0x6d99b64c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip
    ([0xb99b264c9886]))) (.fork (.tip ([0xa19b264c9886])) (.tip ([0xa99a864c9886])))) (.fork (.fork
    (.tip ([0xb99ae64c9886])) (.tip ([0xb99b264c9886]))) (.tip ([0x6d9b264c9886])))) (.fork (.fork
    (.fork (.tip ([0x6d99d64c9886])) (.tip ([0x6d9b264c9886]))) (.fork (.tip ([0x6d9ae64c9886]))
    (.tip ([0xb99ae64c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xa19b264c9886])))
    (.tip ([0x6d9ae64c9886]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb99b264c9886])) (.tip ([0x7599d64c9886]))) (.fork (.tip ([0xb99b264c9886])) (.tip
    ([0xb99ae64c9886])))) (.fork (.fork (.tip ([0x6d99d64c9886])) (.tip ([0x6d9b264c9886]))) (.fork
    (.tip ([0xa19b264c9886])) (.tip ([0xa99a864c9886]))))) (.fork (.fork (.fork (.tip
    ([0xa99b264c9886])) (.tip ([0xa19b264c9886]))) (.fork (.tip ([0x6d9ae64c9886])) (.tip
    ([0x759b264c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x759ae64c9886]))) (.tip
    ([0x759b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0xb99ae64c9886]))) (.fork (.tip ([0x7599d64c9886])) (.tip ([0xb99b264c9886])))) (.fork (.fork
    (.tip ([0xb99ae64c9886])) (.tip ([0xa99b264c9886]))) (.fork (.tip ([0x6d9ae64c9886])) (.tip
    ([0x759b264c9886]))))) (.fork (.fork (.fork (.tip ([0xa99aa64c9886])) (.tip ([0x6d9b264c9886])))
    (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xb99ae64c9886])))) (.fork (.fork (.tip
    ([0x6d9b264c9886])) (.tip ([0xa19a864c9886]))) (.tip ([0xb99b264c9886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0xb99b264c9886])) (.tip ([0x6d9b264c9886]))) (.fork (.tip
    ([0x6d99b64c9886])) (.tip ([0x759ae64c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0xa99aa64c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x759b264c9886]))))) (.fork (.fork
    (.fork (.tip ([0x7599d64c9886])) (.tip ([0x7599d64c9886]))) (.fork (.tip ([0x6d9b264c9886]))
    (.tip ([0xa99b264c9886])))) (.fork (.fork (.tip ([0x6d9a864c9886])) (.tip ([0xb99ae64c9886])))
    (.tip ([0x6d9b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x6d9b264c9886]))) (.fork (.tip ([0xa99b264c9886])) (.tip ([0x759b264c9886])))) (.fork (.fork
    (.tip ([0x759b264c9886])) (.tip ([0xb99ae64c9886]))) (.tip ([0x6d9ae64c9886])))) (.fork (.fork
    (.fork (.tip ([0x6d99d64c9886])) (.tip ([0xa19b264c9886]))) (.fork (.tip ([0x6d99d64c9886]))
    (.tip ([0x6d9b264c9886])))) (.fork (.fork (.tip ([0x6d9aa64c9886])) (.tip ([0xb99b264c9886])))
    (.tip ([0x6d9b264c9886])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb99b264c9886])) (.tip ([0x7599d64c9886]))) (.fork (.tip ([0x6d9aa64c9886])) (.tip
    ([0x6d9aa64c9886])))) (.fork (.fork (.tip ([0x6d9aa64c9886])) (.tip ([0xb99b264c9886]))) (.fork
    (.tip ([0x6d9b264c9886])) (.tip ([0xa19b264c9886]))))) (.fork (.fork (.fork (.tip
    ([0x759b264c9886])) (.tip ([0xa19ae64c9886]))) (.fork (.tip ([0x6d9ae64c9886])) (.tip
    ([0x759b264c9886])))) (.fork (.fork (.tip ([0xb99b264c9886])) (.tip ([0x6d9a864c9886]))) (.tip
    ([0xa19b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x6d9ae64c9886]))) (.fork (.tip ([0x7599d64c9886])) (.tip ([0xa19b264c9886])))) (.fork (.fork
    (.tip ([0xb99ae64c9886])) (.tip ([0xa99b264c9886]))) (.fork (.tip ([0x6d9ae64c9886])) (.tip
    ([0x759ae64c9886]))))) (.fork (.fork (.fork (.tip ([0xa99aa64c9886])) (.tip ([0x6d9b264c9886])))
    (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x759b264c9886])))) (.fork (.fork (.tip
    ([0x6d9ae64c9886])) (.tip ([0xa19b264c9886]))) (.tip ([0xb99ae64c9886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xb99b264c9886]))) (.fork (.tip
    ([0xa19ae64c9886])) (.tip ([0x6d9b264c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x6d9ae64c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xb99b264c9886]))))) (.fork (.fork
    (.fork (.tip ([0xa99b264c9886])) (.tip ([0xb99ae64c9886]))) (.fork (.tip ([0x6d9b264c9886]))
    (.tip ([0xa99b264c9886])))) (.fork (.fork (.tip ([0xb99ae64c9886])) (.tip ([0xb99b264c9886])))
    (.tip ([0x6d9b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0xb99ae64c9886]))) (.fork (.tip ([0x6d99b64c9886])) (.tip ([0xb99b264c9886])))) (.fork (.fork
    (.tip ([0x759b264c9886])) (.tip ([0xb99b264c9886]))) (.tip ([0x6d9b264c9886])))) (.fork (.fork
    (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xa19b264c9886]))) (.fork (.tip ([0x6d9b264c9886]))
    (.tip ([0xb99b264c9886])))) (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xa19b264c9886])))
    (.tip ([0x6d9b264c9886]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6d9ae64c9886])) (.tip ([0xb99ae64c9886]))) (.fork (.tip ([0xb99b264c9886])) (.tip
    ([0xb99b264c9886])))) (.fork (.fork (.tip ([0x6d99d64c9886])) (.tip ([0x6d9b264c9886]))) (.fork
    (.tip ([0xb99b264c9886])) (.tip ([0xa19b264c9886]))))) (.fork (.fork (.fork (.tip
    ([0x6d9ae64c9886])) (.tip ([0xb99b264c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x759ae64c9886])))) (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xb99ae64c9886]))) (.tip
    ([0x6d9b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0xb99ae64c9886]))) (.fork (.tip ([0xa19a864c9886])) (.tip ([0xb99b264c9886])))) (.fork (.fork
    (.tip ([0xb99ae64c9886])) (.tip ([0xb99b264c9886]))) (.fork (.tip ([0xb99ae64c9886])) (.tip
    ([0x759b264c9886]))))) (.fork (.fork (.fork (.tip ([0xa99aa64c9886])) (.tip ([0xb99b264c9886])))
    (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xb99ae64c9886])))) (.fork (.fork (.tip
    ([0x6d9b264c9886])) (.tip ([0xa99b264c9886]))) (.tip ([0x6d9b264c9886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x6d9ae64c9886]))) (.fork (.tip
    ([0x6d99b64c9886])) (.tip ([0x759b264c9886])))) (.fork (.fork (.tip ([0x6d9aa64c9886])) (.tip
    ([0xa19b264c9886]))) (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0x759b264c9886]))))) (.fork (.fork
    (.fork (.tip ([0xb99ae64c9886])) (.tip ([0xa19b264c9886]))) (.fork (.tip ([0x7599d64c9886]))
    (.tip ([0x759b264c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x6d9ae64c9886])))
    (.tip ([0x6d9ae64c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip
    ([0x6d99b64c9886]))) (.fork (.tip ([0xb99b264c9886])) (.tip ([0x759ae64c9886])))) (.fork (.fork
    (.tip ([0x6d9b264c9886])) (.tip ([0x6d9ae64c9886]))) (.tip ([0x6d9ae64c9886])))) (.fork (.fork
    (.fork (.tip ([0x6d99d64c9886])) (.tip ([0xa99b264c9886]))) (.fork (.tip ([0x6d9ae64c9886]))
    (.tip ([0x6d9b264c9886])))) (.fork (.fork (.tip ([0x6d9a864c9886])) (.tip ([0x7599d64c9886])))
    (.tip ([0x6d9ae64c9886])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0xb99b264c9886])) (.tip ([0x6d9b264c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0xb99ae64c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xa99aa64c9886]))) (.fork
    (.tip ([0xa19ae64c9886])) (.tip ([0xb99ae64c9886]))))) (.fork (.fork (.fork (.tip
    ([0x6d99d64c9886])) (.tip ([0x6d99b64c9886]))) (.fork (.tip ([0x6d99b64c9886])) (.tip
    ([0x759b264c9886])))) (.fork (.fork (.tip ([0x6d99b64c9886])) (.tip ([0x6d9ae64c9886]))) (.tip
    ([0x6d9b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x6d9b264c9886]))) (.fork (.tip ([0xb99b264c9886])) (.tip ([0x759b264c9886])))) (.fork (.fork
    (.tip ([0x6d9ae64c9886])) (.tip ([0xb99ae64c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x759ae64c9886]))))) (.fork (.fork (.fork (.tip ([0x6d99b64c9886])) (.tip ([0xa19b264c9886])))
    (.fork (.tip ([0x7599d64c9886])) (.tip ([0x759b264c9886])))) (.fork (.fork (.tip
    ([0x6d9b264c9886])) (.tip ([0x6d9aa64c9886]))) (.tip ([0x759b264c9886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x7599d64c9886]))) (.fork (.tip
    ([0xa19ae64c9886])) (.tip ([0xb99ae64c9886])))) (.fork (.fork (.tip ([0xa99b264c9886])) (.tip
    ([0x6d9b264c9886]))) (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xa19ae64c9886]))))) (.fork (.fork
    (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x759b264c9886]))) (.fork (.tip ([0x6d9ae64c9886]))
    (.tip ([0xa99ae64c9886])))) (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xb99ae64c9886])))
    (.tip ([0x6d99b64c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0xb99ae64c9886]))) (.fork (.tip ([0xb99b264c9886])) (.tip ([0xa99b264c9886])))) (.fork (.fork
    (.tip ([0xb99b264c9886])) (.tip ([0xb99ae64c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x759ae64c9886]))))) (.fork (.fork (.fork (.tip ([0xb99ae64c9886])) (.tip ([0x6d99b64c9886])))
    (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xb99b264c9886])))) (.fork (.fork (.tip
    ([0xb99ae64c9886])) (.tip ([0xa99aa64c9886]))) (.tip ([0x6d9b264c9886]))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0xb99b264c9886])) (.tip ([0x7599d64c9886]))) (.fork (.tip
    ([0xb99b264c9886])) (.tip ([0xb99b264c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x6d9a864c9886]))) (.fork (.tip ([0xb99ae64c9886])) (.tip ([0xa99ae64c9886]))))) (.fork (.fork
    (.fork (.tip ([0x759b264c9886])) (.tip ([0xb99b264c9886]))) (.fork (.tip ([0x6d9b264c9886]))
    (.tip ([0x759ae64c9886])))) (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0x759b264c9886])))
    (.tip ([0x759b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d99d64c9886])) (.tip
    ([0xb99b264c9886]))) (.fork (.tip ([0x759b264c9886])) (.tip ([0xa19a864c9886])))) (.fork (.fork
    (.tip ([0xb99b264c9886])) (.tip ([0xa99a864c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x759aa64c9886]))))) (.fork (.fork (.fork (.tip ([0xa99b264c9886])) (.tip ([0x6d9b264c9886])))
    (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xb99b264c9886])))) (.fork (.fork (.tip
    ([0x6d9ae64c9886])) (.tip ([0xa19b264c9886]))) (.tip ([0x6d99b64c9886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x759ae64c9886])) (.tip ([0x6d9b264c9886]))) (.fork (.tip
    ([0xb99b264c9886])) (.tip ([0x759ae64c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0xa99b264c9886]))) (.fork (.tip ([0x6d9a864c9886])) (.tip ([0xa99aa64c9886]))))) (.fork (.fork
    (.fork (.tip ([0x7599d64c9886])) (.tip ([0x759b264c9886]))) (.fork (.tip ([0x6d9b264c9886]))
    (.tip ([0xa99ae64c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xa19a864c9886])))
    (.tip ([0x6d9b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x6d99b64c9886]))) (.fork (.tip ([0x6d99b64c9886])) (.tip ([0xa99aa64c9886])))) (.fork (.fork
    (.tip ([0x759b264c9886])) (.tip ([0xb99b264c9886]))) (.tip ([0x6d9b264c9886])))) (.fork (.fork
    (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xb99ae64c9886]))) (.fork (.tip ([0x6d9b264c9886]))
    (.tip ([0x6d9ae64c9886])))) (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xb99ae64c9886])))
    (.tip ([0x6d9b264c9886])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6d99b64c9886])) (.tip ([0x7599d64c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x6d9a864c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xa19a864c9886]))) (.fork
    (.tip ([0xa19ae64c9886])) (.tip ([0xb99ae64c9886]))))) (.fork (.fork (.fork (.tip
    ([0x6d9ae64c9886])) (.tip ([0xa19b264c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x759b264c9886])))) (.fork (.fork (.tip ([0xb99ae64c9886])) (.tip ([0x6d9ae64c9886]))) (.tip
    ([0xb99b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x6d9b264c9886]))) (.fork (.tip ([0x759b264c9886])) (.tip ([0xb99ae64c9886])))) (.fork (.fork
    (.tip ([0xb99b264c9886])) (.tip ([0xb99ae64c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x759ae64c9886]))))) (.fork (.fork (.fork (.tip ([0xa99b264c9886])) (.tip ([0x6d9b264c9886])))
    (.fork (.tip ([0x7599d64c9886])) (.tip ([0x759b264c9886])))) (.fork (.fork (.tip
    ([0x6d9aa64c9886])) (.tip ([0x6d9a864c9886]))) (.tip ([0xb99b264c9886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d99b64c9886])) (.tip ([0x6d9aa64c9886]))) (.fork (.tip
    ([0xa19b264c9886])) (.tip ([0x6d9ae64c9886])))) (.fork (.fork (.tip ([0xa99ae64c9886])) (.tip
    ([0x6d9b264c9886]))) (.fork (.tip ([0xa99ae64c9886])) (.tip ([0xa19a864c9886]))))) (.fork (.fork
    (.fork (.tip ([0xa99b264c9886])) (.tip ([0xb99b264c9886]))) (.fork (.tip ([0x6d9b264c9886]))
    (.tip ([0xa99ae64c9886])))) (.fork (.fork (.tip ([0xb99b264c9886])) (.tip ([0xb99ae64c9886])))
    (.tip ([0x6d99b64c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0xb99b264c9886]))) (.fork (.tip ([0xa19ae64c9886])) (.tip ([0xa99aa64c9886])))) (.fork (.fork
    (.tip ([0x6d9b264c9886])) (.tip ([0xb99ae64c9886]))) (.tip ([0x6d9b264c9886])))) (.fork (.fork
    (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x6d99b64c9886]))) (.fork (.tip ([0x6d9b264c9886]))
    (.tip ([0xb99ae64c9886])))) (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xb99ae64c9886])))
    (.tip ([0x6d9b264c9886]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6d9b264c9886])) (.tip ([0xb99b264c9886]))) (.fork (.tip ([0xb99b264c9886])) (.tip
    ([0xb99ae64c9886])))) (.fork (.fork (.tip ([0x6d99d64c9886])) (.tip ([0x6d9a864c9886]))) (.fork
    (.tip ([0xb99ae64c9886])) (.tip ([0xa99ae64c9886]))))) (.fork (.fork (.fork (.tip
    ([0x6d9b264c9886])) (.tip ([0xa19ae64c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x759b264c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xb99b264c9886]))) (.tip
    ([0x6d99b64c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0xb99b264c9886]))) (.fork (.tip ([0xa19b264c9886])) (.tip ([0xa19a864c9886])))) (.fork (.fork
    (.tip ([0xb99b264c9886])) (.tip ([0xb99ae64c9886]))) (.fork (.tip ([0xb99b264c9886])) (.tip
    ([0x759ae64c9886]))))) (.fork (.fork (.fork (.tip ([0x7599d64c9886])) (.tip ([0x6d99b64c9886])))
    (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xb99b264c9886])))) (.fork (.fork (.tip
    ([0x6d9ae64c9886])) (.tip ([0xb99ae64c9886]))) (.tip ([0x6d99b64c9886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x6d9ae64c9886]))) (.fork (.tip
    ([0x6d9b264c9886])) (.tip ([0xb99ae64c9886])))) (.fork (.fork (.tip ([0x6d9aa64c9886])) (.tip
    ([0xb99ae64c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x759ae64c9886]))))) (.fork (.fork
    (.fork (.tip ([0xb99b264c9886])) (.tip ([0xa19b264c9886]))) (.fork (.tip ([0x759b264c9886]))
    (.tip ([0x759b264c9886])))) (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0x6d9b264c9886])))
    (.tip ([0x6d9b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x6d99b64c9886]))) (.fork (.tip ([0x6d99b64c9886])) (.tip ([0x759b264c9886])))) (.fork (.fork
    (.tip ([0x6d99b64c9886])) (.tip ([0x6d9b264c9886]))) (.tip ([0x6d9b264c9886])))) (.fork (.fork
    (.fork (.tip ([0x6d99d64c9886])) (.tip ([0xb99ae64c9886]))) (.fork (.tip ([0x6d9b264c9886]))
    (.tip ([0x6d9ae64c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x759b264c9886])))
    (.tip ([0x6d9b264c9886]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6d99b64c9886])) (.tip ([0x6d9b264c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x6d9a864c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xb99ae64c9886]))) (.fork
    (.tip ([0xa19ae64c9886])) (.tip ([0xa99aa64c9886]))))) (.fork (.fork (.fork (.tip
    ([0x6d99d64c9886])) (.tip ([0xb99b264c9886]))) (.fork (.tip ([0xb99ae64c9886])) (.tip
    ([0x759b264c9886])))) (.fork (.fork (.tip ([0x6d99b64c9886])) (.tip ([0x6d9ae64c9886]))) (.tip
    ([0xb99b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x6d9b264c9886]))) (.fork (.tip ([0x759b264c9886])) (.tip ([0x759ae64c9886])))) (.fork (.fork
    (.tip ([0x6d9b264c9886])) (.tip ([0xa19a864c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x759aa64c9886]))))) (.fork (.fork (.fork (.tip ([0xb99ae64c9886])) (.tip ([0xa19b264c9886])))
    (.fork (.tip ([0xb99ae64c9886])) (.tip ([0x759ae64c9886])))) (.fork (.fork (.tip
    ([0x6d9ae64c9886])) (.tip ([0x6d9ae64c9886]))) (.tip ([0x6d99b64c9886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x6d99d64c9886]))) (.fork (.tip
    ([0xa19ae64c9886])) (.tip ([0xb99ae64c9886])))) (.fork (.fork (.tip ([0xa99b264c9886])) (.tip
    ([0x6d9b264c9886]))) (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xb99ae64c9886]))))) (.fork (.fork
    (.fork (.tip ([0xa99b264c9886])) (.tip ([0x759b264c9886]))) (.fork (.tip ([0x6d9b264c9886]))
    (.tip ([0xa99b264c9886])))) (.fork (.fork (.tip ([0xb99b264c9886])) (.tip ([0xa99aa64c9886])))
    (.tip ([0x6d99b64c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0xb99ae64c9886]))) (.fork (.tip ([0xa19b264c9886])) (.tip ([0xa19a864c9886])))) (.fork (.fork
    (.tip ([0xb99b264c9886])) (.tip ([0xb99ae64c9886]))) (.tip ([0x6d9b264c9886])))) (.fork (.fork
    (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x6d99b64c9886]))) (.fork (.tip ([0x6d9b264c9886]))
    (.tip ([0xa19a864c9886])))) (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xa19a864c9886])))
    (.tip ([0x6d9b264c9886]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6d9b264c9886])) (.tip ([0x7599d64c9886]))) (.fork (.tip ([0xb99b264c9886])) (.tip
    ([0xa19a864c9886])))) (.fork (.fork (.tip ([0x6d99d64c9886])) (.tip ([0x6d9ae64c9886]))) (.fork
    (.tip ([0xa19a864c9886])) (.tip ([0xa99ae64c9886]))))) (.fork (.fork (.fork (.tip
    ([0xa99ae64c9886])) (.tip ([0xa19b264c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x759b264c9886])))) (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xb99b264c9886]))) (.tip
    ([0x759b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0xa19b264c9886]))) (.fork (.tip ([0xb99b264c9886])) (.tip ([0xb99ae64c9886])))) (.fork (.fork
    (.tip ([0xa19b264c9886])) (.tip ([0xa99ae64c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x759aa64c9886]))))) (.fork (.fork (.fork (.tip ([0x759b264c9886])) (.tip ([0x6d9b264c9886])))
    (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xa99b264c9886])))) (.fork (.fork (.tip
    ([0x6d9a864c9886])) (.tip ([0xb99ae64c9886]))) (.tip ([0xb99ae64c9886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0xb99b264c9886])) (.tip ([0x6d9b264c9886]))) (.fork (.tip
    ([0xb99b264c9886])) (.tip ([0xa99ae64c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x6d9aa64c9886]))) (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0x759ae64c9886]))))) (.fork (.fork
    (.fork (.tip ([0x7599d64c9886])) (.tip ([0xb99b264c9886]))) (.fork (.tip ([0x6d9ae64c9886]))
    (.tip ([0xa99b264c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x6d9b264c9886])))
    (.tip ([0x6d9b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d99d64c9886])) (.tip
    ([0x6d99b64c9886]))) (.fork (.tip ([0xa99b264c9886])) (.tip ([0x759b264c9886])))) (.fork (.fork
    (.tip ([0xa99b264c9886])) (.tip ([0xb99b264c9886]))) (.tip ([0x6d9b264c9886])))) (.fork (.fork
    (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xa19a864c9886]))) (.fork (.tip ([0x6d9b264c9886]))
    (.tip ([0x6d9ae64c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xb99ae64c9886])))
    (.tip ([0x6d9b264c9886])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb99ae64c9886])) (.tip ([0xb99b264c9886]))) (.fork (.tip ([0x759aa64c9886])) (.tip
    ([0xb99b264c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xb99ae64c9886]))) (.fork
    (.tip ([0x6d99b64c9886])) (.tip ([0xa19a864c9886]))))) (.fork (.fork (.fork (.tip
    ([0x759ae64c9886])) (.tip ([0xb99b264c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x759b264c9886])))) (.fork (.fork (.tip ([0xb99ae64c9886])) (.tip ([0x759ae64c9886]))) (.tip
    ([0xb99b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip
    ([0x6d9b264c9886]))) (.fork (.tip ([0xb99b264c9886])) (.tip ([0xa19a864c9886])))) (.fork (.fork
    (.tip ([0xb99b264c9886])) (.tip ([0xa99aa64c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0x759a864c9886]))))) (.fork (.fork (.fork (.tip ([0xb99b264c9886])) (.tip ([0x6d9b264c9886])))
    (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x759ae64c9886])))) (.fork (.fork (.tip
    ([0x6d9a864c9886])) (.tip ([0xa19a864c9886]))) (.tip ([0x6d99b64c9886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xb99b264c9886]))) (.fork (.tip
    ([0xa19b264c9886])) (.tip ([0x6d9a864c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0xb99b264c9886]))) (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xb99ae64c9886]))))) (.fork (.fork
    (.fork (.tip ([0xa99ae64c9886])) (.tip ([0x759b264c9886]))) (.fork (.tip ([0x6d9ae64c9886]))
    (.tip ([0xa99b264c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xb99ae64c9886])))
    (.tip ([0x6d9b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0xb99ae64c9886]))) (.fork (.tip ([0xb99b264c9886])) (.tip ([0xb99ae64c9886])))) (.fork (.fork
    (.tip ([0x759b264c9886])) (.tip ([0xb99ae64c9886]))) (.tip ([0x6d9b264c9886])))) (.fork (.fork
    (.fork (.tip ([0x6d99d64c9886])) (.tip ([0xa19a864c9886]))) (.fork (.tip ([0x6d9ae64c9886]))
    (.tip ([0xb99ae64c9886])))) (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0xa19a864c9886])))
    (.tip ([0x6d9b264c9886]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6d9ae64c9886])) (.tip ([0x7599d64c9886]))) (.fork (.tip ([0xb99b264c9886])) (.tip
    ([0xb99ae64c9886])))) (.fork (.fork (.tip ([0x6d99d64c9886])) (.tip ([0x6d9ae64c9886]))) (.fork
    (.tip ([0xb99ae64c9886])) (.tip ([0xa19ae64c9886]))))) (.fork (.fork (.fork (.tip
    ([0x6d9b264c9886])) (.tip ([0xb99b264c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0xa99b264c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xb99ae64c9886]))) (.tip
    ([0x6d99b64c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip
    ([0xb99ae64c9886]))) (.fork (.tip ([0xb99b264c9886])) (.tip ([0xb99ae64c9886])))) (.fork (.fork
    (.tip ([0xb99b264c9886])) (.tip ([0xb99ae64c9886]))) (.fork (.tip ([0xb99b264c9886])) (.tip
    ([0x759a864c9886]))))) (.fork (.fork (.fork (.tip ([0xa99aa64c9886])) (.tip ([0xb99ae64c9886])))
    (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xa99b264c9886])))) (.fork (.fork (.tip
    ([0x6d9ae64c9886])) (.tip ([0xa99aa64c9886]))) (.tip ([0x6d9b264c9886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d99b64c9886])) (.tip ([0x6d9ae64c9886]))) (.fork (.tip
    ([0x6d9b264c9886])) (.tip ([0x759ae64c9886])))) (.fork (.fork (.tip ([0x6d9aa64c9886])) (.tip
    ([0xa19a864c9886]))) (.fork (.tip ([0x6d9b264c9886])) (.tip ([0x759a864c9886]))))) (.fork (.fork
    (.fork (.tip ([0x6d99b64c9886])) (.tip ([0xa19b264c9886]))) (.fork (.tip ([0x7599d64c9886]))
    (.tip ([0x759ae64c9886])))) (.fork (.fork (.tip ([0x6d9ae64c9886])) (.tip ([0x6d9b264c9886])))
    (.tip ([0x759b264c9886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d99d64c9886])) (.tip
    ([0x6d99b64c9886]))) (.fork (.tip ([0xb99ae64c9886])) (.tip ([0x759b264c9886])))) (.fork (.fork
    (.tip ([0x6d99b64c9886])) (.tip ([0x6d9b264c9886]))) (.tip ([0x6d9b264c9886])))) (.fork (.fork
    (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xa99aa64c9886]))) (.fork (.tip ([0x6d9aa64c9886]))
    (.tip ([0x6d9ae64c9886])))) (.fork (.fork (.tip ([0x6d9b264c9886])) (.tip ([0xa19a864c9886])))
    (.tip ([0x6d9b264c9886]))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xb99b364cd886])) (.tip ([0x6d9b364cd886]))) (.fork (.tip
    ([0x6d9ae64cd886])) (.tip ([0xb99b364cd886])))) (.fork (.fork (.tip ([0x6d9aa64cd886])) (.tip
    ([0xa99b364cd886]))) (.fork (.tip ([0xa19b364cd886])) (.tip ([0xb99b364cd886]))))) (.fork (.fork
    (.fork (.tip ([0x6d9b364cd886])) (.tip ([0x6d9b364cd886]))) (.fork (.tip ([0xcd99b64cd886]))
    (.tip ([0x759b364cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0x6d9ae64cd886])))
    (.tip ([0x6d9b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0xcd99b64cd886])) (.tip
    ([0x6d9ae64cd886]))) (.fork (.tip ([0xcd99b64cd886])) (.tip ([0x759a864cd886])))) (.fork (.fork
    (.tip ([0x6d9b364cd886])) (.tip ([0xb99b364cd886]))) (.fork (.tip ([0x6d9a864cd886])) (.tip
    ([0x759b364cd886]))))) (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xa19ae64cd886])))
    (.fork (.tip ([0xcd99d64cd886])) (.tip ([0x759b364cd886])))) (.fork (.fork (.tip
    ([0x6d9a864cd886])) (.tip ([0x6d9a864cd886]))) (.tip ([0xcd99d64cd886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0x759b364cd886]))) (.fork (.tip
    ([0xa19b364cd886])) (.tip ([0xb99b364cd886])))) (.fork (.fork (.tip ([0x6d9aa64cd886])) (.tip
    ([0x6d9aa64cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xa19b364cd886]))))) (.fork (.fork
    (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xb99b364cd886]))) (.fork (.tip ([0x6d9b364cd886]))
    (.tip ([0xa99b364cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xb99b364cd886])))
    (.tip ([0x6d9b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0xb99b364cd886]))) (.fork (.tip ([0xcd9ae64cd886])) (.tip ([0x759a864cd886])))) (.fork (.fork
    (.tip ([0xcd9ae64cd886])) (.tip ([0xb99b364cd886]))) (.fork (.tip ([0xcd9ae64cd886])) (.tip
    ([0x759b364cd886]))))) (.fork (.fork (.fork (.tip ([0xb99b364cd886])) (.tip ([0x6d9b364cd886])))
    (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xcd9aa64cd886])))) (.fork (.fork (.tip
    ([0xb99b364cd886])) (.tip ([0xa99b364cd886]))) (.tip ([0x6d9b364cd886]))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0xb99b364cd886])) (.tip ([0xcd9ae64cd886]))) (.fork (.tip
    ([0x759aa64cd886])) (.tip ([0xcd9ae64cd886])))) (.fork (.fork (.tip ([0x6d99d64cd886])) (.tip
    ([0x6d9b364cd886]))) (.fork (.tip ([0xb99b364cd886])) (.tip ([0xa99b364cd886]))))) (.fork (.fork
    (.fork (.tip ([0x759b364cd886])) (.tip ([0xb99b364cd886]))) (.fork (.tip ([0x6d9b364cd886]))
    (.tip ([0x759b364cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0x759a864cd886])))
    (.tip ([0x759b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x6d9ae64cd886]))) (.fork (.tip ([0xcd9ae64cd886])) (.tip ([0xa19b364cd886])))) (.fork (.fork
    (.tip ([0xcd9ae64cd886])) (.tip ([0xa99a864cd886]))) (.fork (.tip ([0x6d9ae64cd886])) (.tip
    ([0x759aa64cd886]))))) (.fork (.fork (.fork (.tip ([0xcd9ae64cd886])) (.tip ([0x6d9ae64cd886])))
    (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xcd9aa64cd886])))) (.fork (.fork (.tip
    ([0x6d9b364cd886])) (.tip ([0xcd9ae64cd886]))) (.tip ([0x6d9b364cd886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0x6d9b364cd886]))) (.fork (.tip
    ([0xa19ae64cd886])) (.tip ([0x759ae64cd886])))) (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip
    ([0xcd9ae64cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xa99b364cd886]))))) (.fork (.fork
    (.fork (.tip ([0x759b364cd886])) (.tip ([0xcd99d64cd886]))) (.fork (.tip ([0x6d9b364cd886]))
    (.tip ([0xa99b364cd886])))) (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xa19b364cd886])))
    (.tip ([0x6d9b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0xcd9ae64cd886]))) (.fork (.tip ([0xcd9ae64cd886])) (.tip ([0xa99b364cd886])))) (.fork (.fork
    (.tip ([0x759b364cd886])) (.tip ([0xcd9a864cd886]))) (.tip ([0x6d9b364cd886])))) (.fork (.fork
    (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xb99b364cd886]))) (.fork (.tip ([0x6d99d64cd886]))
    (.tip ([0x6d9b364cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xb99b364cd886])))
    (.tip ([0x6d9ae64cd886])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xcd99b64cd886])) (.tip ([0x6d9b364cd886]))) (.fork (.tip ([0x6d9ae64cd886])) (.tip
    ([0x6d9a864cd886])))) (.fork (.fork (.tip ([0x6d9aa64cd886])) (.tip ([0xa19b364cd886]))) (.fork
    (.tip ([0xa19b364cd886])) (.tip ([0xb99b364cd886]))))) (.fork (.fork (.fork (.tip
    ([0x6d9b364cd886])) (.tip ([0xa19b364cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x759b364cd886])))) (.fork (.fork (.tip ([0xb99b364cd886])) (.tip ([0x6d9aa64cd886]))) (.tip
    ([0xa19b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x6d9a864cd886]))) (.fork (.tip ([0xcd99d64cd886])) (.tip ([0xb99b364cd886])))) (.fork (.fork
    (.tip ([0x6d9ae64cd886])) (.tip ([0xb99b364cd886]))) (.fork (.tip ([0x6d9ae64cd886])) (.tip
    ([0x759b364cd886]))))) (.fork (.fork (.fork (.tip ([0xcd99b64cd886])) (.tip ([0xa19ae64cd886])))
    (.fork (.tip ([0x759b364cd886])) (.tip ([0x759b364cd886])))) (.fork (.fork (.tip
    ([0x6d9b364cd886])) (.tip ([0x6d9aa64cd886]))) (.tip ([0xcd99b64cd886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x759b364cd886])) (.tip ([0x6d99d64cd886]))) (.fork (.tip
    ([0xb99b364cd886])) (.tip ([0x6d9b364cd886])))) (.fork (.fork (.tip ([0xa99b364cd886])) (.tip
    ([0x6d9a864cd886]))) (.fork (.tip ([0xa99b364cd886])) (.tip ([0xa19b364cd886]))))) (.fork (.fork
    (.fork (.tip ([0xa99ae64cd886])) (.tip ([0xcd99d64cd886]))) (.fork (.tip ([0x6d9ae64cd886]))
    (.tip ([0xa99b364cd886])))) (.fork (.fork (.tip ([0xcd9ae64cd886])) (.tip ([0xb99b364cd886])))
    (.tip ([0x6d9b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0xcd9a864cd886]))) (.fork (.tip ([0xa19b364cd886])) (.tip ([0xa99b364cd886])))) (.fork (.fork
    (.tip ([0xcd9ae64cd886])) (.tip ([0xb99b364cd886]))) (.tip ([0x6d9ae64cd886])))) (.fork (.fork
    (.fork (.tip ([0x6d99d64cd886])) (.tip ([0x6d9b364cd886]))) (.fork (.tip ([0x6d9b364cd886]))
    (.tip ([0xb99b364cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xb99b364cd886])))
    (.tip ([0x6d9ae64cd886]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6d9b364cd886])) (.tip ([0xcd99d64cd886]))) (.fork (.tip ([0xb99b364cd886])) (.tip
    ([0xb99b364cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0x6d9b364cd886]))) (.fork
    (.tip ([0xb99b364cd886])) (.tip ([0xa99b364cd886]))))) (.fork (.fork (.fork (.tip
    ([0xa99b364cd886])) (.tip ([0xa19b364cd886]))) (.fork (.tip ([0x6d9ae64cd886])) (.tip
    ([0x759b364cd886])))) (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xcd9ae64cd886]))) (.tip
    ([0xcd99b64cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0xcd9a864cd886]))) (.fork (.tip ([0xcd9ae64cd886])) (.tip ([0xa19b364cd886])))) (.fork (.fork
    (.tip ([0xcd9a864cd886])) (.tip ([0xb99b364cd886]))) (.fork (.tip ([0x6d9aa64cd886])) (.tip
    ([0x759b364cd886]))))) (.fork (.fork (.fork (.tip ([0xcd99d64cd886])) (.tip ([0x6d9ae64cd886])))
    (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xcd9aa64cd886])))) (.fork (.fork (.tip
    ([0x6d9b364cd886])) (.tip ([0xb99b364cd886]))) (.tip ([0xcd99b64cd886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0x6d9ae64cd886]))) (.fork (.tip
    ([0xcd9ae64cd886])) (.tip ([0xb99b364cd886])))) (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip
    ([0xb99b364cd886]))) (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0x759b364cd886]))))) (.fork (.fork
    (.fork (.tip ([0xcd99b64cd886])) (.tip ([0xcd9ae64cd886]))) (.fork (.tip ([0x6d9b364cd886]))
    (.tip ([0xa19b364cd886])))) (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0x6d9ae64cd886])))
    (.tip ([0x6d9b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d99d64cd886])) (.tip
    ([0x6d9b364cd886]))) (.fork (.tip ([0xa99ae64cd886])) (.tip ([0x759b364cd886])))) (.fork (.fork
    (.tip ([0x6d9b364cd886])) (.tip ([0xcd9ae64cd886]))) (.tip ([0x6d9b364cd886])))) (.fork (.fork
    (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xb99b364cd886]))) (.fork (.tip ([0x6d99d64cd886]))
    (.tip ([0x6d9b364cd886])))) (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xcd9a864cd886])))
    (.tip ([0x6d9b364cd886]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xcd99b64cd886])) (.tip ([0x6d9ae64cd886]))) (.fork (.tip ([0x6d9ae64cd886])) (.tip
    ([0x6d9a864cd886])))) (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xb99b364cd886]))) (.fork
    (.tip ([0xa19b364cd886])) (.tip ([0xa99b364cd886]))))) (.fork (.fork (.fork (.tip
    ([0x6d9b364cd886])) (.tip ([0xcd99b64cd886]))) (.fork (.tip ([0xb99b364cd886])) (.tip
    ([0x759ae64cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0x6d9ae64cd886]))) (.tip
    ([0x6d9ae64cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x6d9ae64cd886]))) (.fork (.tip ([0xcd9ae64cd886])) (.tip ([0x759ae64cd886])))) (.fork (.fork
    (.tip ([0x6d9aa64cd886])) (.tip ([0xa19b364cd886]))) (.fork (.tip ([0x6d9ae64cd886])) (.tip
    ([0x759b364cd886]))))) (.fork (.fork (.fork (.tip ([0xb99b364cd886])) (.tip ([0xa19b364cd886])))
    (.fork (.tip ([0xb99b364cd886])) (.tip ([0x759b364cd886])))) (.fork (.fork (.tip
    ([0x6d9ae64cd886])) (.tip ([0x6d9b364cd886]))) (.tip ([0xcd99d64cd886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0x6d99d64cd886]))) (.fork (.tip
    ([0xa19b364cd886])) (.tip ([0xb99b364cd886])))) (.fork (.fork (.tip ([0xa99b364cd886])) (.tip
    ([0x6d9ae64cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xb99b364cd886]))))) (.fork (.fork
    (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xcd99d64cd886]))) (.fork (.tip ([0x6d9b364cd886]))
    (.tip ([0xa99b364cd886])))) (.fork (.fork (.tip ([0x6d9a864cd886])) (.tip ([0xa99b364cd886])))
    (.tip ([0xcd99b64cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip
    ([0xb99b364cd886]))) (.fork (.tip ([0xa19b364cd886])) (.tip ([0xa99a864cd886])))) (.fork (.fork
    (.tip ([0xcd9ae64cd886])) (.tip ([0xb99b364cd886]))) (.tip ([0x6d9b364cd886])))) (.fork (.fork
    (.fork (.tip ([0x6d99d64cd886])) (.tip ([0x6d9b364cd886]))) (.fork (.tip ([0x6d9ae64cd886]))
    (.tip ([0xcd9ae64cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xa19b364cd886])))
    (.tip ([0x6d9ae64cd886]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb99b364cd886])) (.tip ([0xcd99d64cd886]))) (.fork (.tip ([0xb99b364cd886])) (.tip
    ([0xcd9ae64cd886])))) (.fork (.fork (.tip ([0x6d99d64cd886])) (.tip ([0x6d9b364cd886]))) (.fork
    (.tip ([0xa19b364cd886])) (.tip ([0xa99a864cd886]))))) (.fork (.fork (.fork (.tip
    ([0xa99b364cd886])) (.tip ([0xa19b364cd886]))) (.fork (.tip ([0x6d9ae64cd886])) (.tip
    ([0x759b364cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0x759ae64cd886]))) (.tip
    ([0x759b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0xcd9ae64cd886]))) (.fork (.tip ([0xcd99d64cd886])) (.tip ([0xb99b364cd886])))) (.fork (.fork
    (.tip ([0xcd9ae64cd886])) (.tip ([0xa99b364cd886]))) (.fork (.tip ([0x6d9ae64cd886])) (.tip
    ([0x759b364cd886]))))) (.fork (.fork (.fork (.tip ([0xcd9aa64cd886])) (.tip ([0x6d9b364cd886])))
    (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xcd9ae64cd886])))) (.fork (.fork (.tip
    ([0x6d9b364cd886])) (.tip ([0xcd9a864cd886]))) (.tip ([0xb99b364cd886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0xb99b364cd886])) (.tip ([0x6d9b364cd886]))) (.fork (.tip
    ([0xcd99b64cd886])) (.tip ([0x759ae64cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0xcd9aa64cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip ([0x759b364cd886]))))) (.fork (.fork
    (.fork (.tip ([0xcd99d64cd886])) (.tip ([0xcd99d64cd886]))) (.fork (.tip ([0x6d9b364cd886]))
    (.tip ([0xa99b364cd886])))) (.fork (.fork (.tip ([0x6d9a864cd886])) (.tip ([0xcd9ae64cd886])))
    (.tip ([0x6d9b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x6d9b364cd886]))) (.fork (.tip ([0xa99b364cd886])) (.tip ([0x759b364cd886])))) (.fork (.fork
    (.tip ([0x759b364cd886])) (.tip ([0xcd9ae64cd886]))) (.tip ([0x6d9ae64cd886])))) (.fork (.fork
    (.fork (.tip ([0x6d99d64cd886])) (.tip ([0xa19b364cd886]))) (.fork (.tip ([0x6d99d64cd886]))
    (.tip ([0x6d9b364cd886])))) (.fork (.fork (.tip ([0x6d9aa64cd886])) (.tip ([0xb99b364cd886])))
    (.tip ([0x6d9b364cd886])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb99b364cd886])) (.tip ([0xcd99d64cd886]))) (.fork (.tip ([0x6d9aa64cd886])) (.tip
    ([0x6d9aa64cd886])))) (.fork (.fork (.tip ([0x6d9aa64cd886])) (.tip ([0xb99b364cd886]))) (.fork
    (.tip ([0x6d9b364cd886])) (.tip ([0xa19b364cd886]))))) (.fork (.fork (.fork (.tip
    ([0x759b364cd886])) (.tip ([0xa19ae64cd886]))) (.fork (.tip ([0x6d9ae64cd886])) (.tip
    ([0x759b364cd886])))) (.fork (.fork (.tip ([0xb99b364cd886])) (.tip ([0x6d9a864cd886]))) (.tip
    ([0xa19b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x6d9ae64cd886]))) (.fork (.tip ([0xcd99d64cd886])) (.tip ([0xa19b364cd886])))) (.fork (.fork
    (.tip ([0xcd9ae64cd886])) (.tip ([0xa99b364cd886]))) (.fork (.tip ([0x6d9ae64cd886])) (.tip
    ([0x759ae64cd886]))))) (.fork (.fork (.fork (.tip ([0xcd9aa64cd886])) (.tip ([0x6d9b364cd886])))
    (.fork (.tip ([0x6d9b364cd886])) (.tip ([0x759b364cd886])))) (.fork (.fork (.tip
    ([0x6d9ae64cd886])) (.tip ([0xa19b364cd886]))) (.tip ([0xcd9ae64cd886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xb99b364cd886]))) (.fork (.tip
    ([0xa19ae64cd886])) (.tip ([0x6d9b364cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x6d9ae64cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xb99b364cd886]))))) (.fork (.fork
    (.fork (.tip ([0xa99b364cd886])) (.tip ([0xcd9ae64cd886]))) (.fork (.tip ([0x6d9b364cd886]))
    (.tip ([0xa99b364cd886])))) (.fork (.fork (.tip ([0xcd9ae64cd886])) (.tip ([0xb99b364cd886])))
    (.tip ([0x6d9b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0xcd9ae64cd886]))) (.fork (.tip ([0xcd99b64cd886])) (.tip ([0xb99b364cd886])))) (.fork (.fork
    (.tip ([0x759b364cd886])) (.tip ([0xb99b364cd886]))) (.tip ([0x6d9b364cd886])))) (.fork (.fork
    (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xa19b364cd886]))) (.fork (.tip ([0x6d9b364cd886]))
    (.tip ([0xb99b364cd886])))) (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xa19b364cd886])))
    (.tip ([0x6d9b364cd886]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6d9ae64cd886])) (.tip ([0xcd9ae64cd886]))) (.fork (.tip ([0xb99b364cd886])) (.tip
    ([0xb99b364cd886])))) (.fork (.fork (.tip ([0x6d99d64cd886])) (.tip ([0x6d9b364cd886]))) (.fork
    (.tip ([0xb99b364cd886])) (.tip ([0xa19b364cd886]))))) (.fork (.fork (.fork (.tip
    ([0x6d9ae64cd886])) (.tip ([0xb99b364cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x759ae64cd886])))) (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xcd9ae64cd886]))) (.tip
    ([0x6d9b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0xcd9ae64cd886]))) (.fork (.tip ([0xcd9a864cd886])) (.tip ([0xb99b364cd886])))) (.fork (.fork
    (.tip ([0xcd9ae64cd886])) (.tip ([0xb99b364cd886]))) (.fork (.tip ([0xcd9ae64cd886])) (.tip
    ([0x759b364cd886]))))) (.fork (.fork (.fork (.tip ([0xcd9aa64cd886])) (.tip ([0xb99b364cd886])))
    (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xcd9ae64cd886])))) (.fork (.fork (.tip
    ([0x6d9b364cd886])) (.tip ([0xa99b364cd886]))) (.tip ([0x6d9b364cd886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0x6d9ae64cd886]))) (.fork (.tip
    ([0xcd99b64cd886])) (.tip ([0x759b364cd886])))) (.fork (.fork (.tip ([0x6d9aa64cd886])) (.tip
    ([0xa19b364cd886]))) (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0x759b364cd886]))))) (.fork (.fork
    (.fork (.tip ([0xcd9ae64cd886])) (.tip ([0xa19b364cd886]))) (.fork (.tip ([0xcd99d64cd886]))
    (.tip ([0x759b364cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0x6d9ae64cd886])))
    (.tip ([0x6d9ae64cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip
    ([0xcd99b64cd886]))) (.fork (.tip ([0xb99b364cd886])) (.tip ([0x759ae64cd886])))) (.fork (.fork
    (.tip ([0x6d9b364cd886])) (.tip ([0x6d9ae64cd886]))) (.tip ([0x6d9ae64cd886])))) (.fork (.fork
    (.fork (.tip ([0x6d99d64cd886])) (.tip ([0xa99b364cd886]))) (.fork (.tip ([0x6d9ae64cd886]))
    (.tip ([0x6d9b364cd886])))) (.fork (.fork (.tip ([0x6d9a864cd886])) (.tip ([0xcd99d64cd886])))
    (.tip ([0x6d9ae64cd886])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0xb99b364cd886])) (.tip ([0x6d9b364cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0xcd9ae64cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xcd9aa64cd886]))) (.fork
    (.tip ([0xa19ae64cd886])) (.tip ([0xcd9ae64cd886]))))) (.fork (.fork (.fork (.tip
    ([0x6d99d64cd886])) (.tip ([0xcd99b64cd886]))) (.fork (.tip ([0xcd99b64cd886])) (.tip
    ([0x759b364cd886])))) (.fork (.fork (.tip ([0xcd99b64cd886])) (.tip ([0x6d9ae64cd886]))) (.tip
    ([0x6d9b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x6d9b364cd886]))) (.fork (.tip ([0xb99b364cd886])) (.tip ([0x759b364cd886])))) (.fork (.fork
    (.tip ([0x6d9ae64cd886])) (.tip ([0xcd9ae64cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x759ae64cd886]))))) (.fork (.fork (.fork (.tip ([0xcd99b64cd886])) (.tip ([0xa19b364cd886])))
    (.fork (.tip ([0xcd99d64cd886])) (.tip ([0x759b364cd886])))) (.fork (.fork (.tip
    ([0x6d9b364cd886])) (.tip ([0x6d9aa64cd886]))) (.tip ([0x759b364cd886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xcd99d64cd886]))) (.fork (.tip
    ([0xa19ae64cd886])) (.tip ([0xcd9ae64cd886])))) (.fork (.fork (.tip ([0xa99b364cd886])) (.tip
    ([0x6d9b364cd886]))) (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xa19ae64cd886]))))) (.fork (.fork
    (.fork (.tip ([0x6d9b364cd886])) (.tip ([0x759b364cd886]))) (.fork (.tip ([0x6d9ae64cd886]))
    (.tip ([0xa99ae64cd886])))) (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xcd9ae64cd886])))
    (.tip ([0xcd99b64cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0xcd9ae64cd886]))) (.fork (.tip ([0xb99b364cd886])) (.tip ([0xa99b364cd886])))) (.fork (.fork
    (.tip ([0xb99b364cd886])) (.tip ([0xcd9ae64cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x759ae64cd886]))))) (.fork (.fork (.fork (.tip ([0xcd9ae64cd886])) (.tip ([0xcd99b64cd886])))
    (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xb99b364cd886])))) (.fork (.fork (.tip
    ([0xcd9ae64cd886])) (.tip ([0xcd9aa64cd886]))) (.tip ([0x6d9b364cd886]))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0xb99b364cd886])) (.tip ([0xcd99d64cd886]))) (.fork (.tip
    ([0xb99b364cd886])) (.tip ([0xb99b364cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x6d9a864cd886]))) (.fork (.tip ([0xcd9ae64cd886])) (.tip ([0xa99ae64cd886]))))) (.fork (.fork
    (.fork (.tip ([0x759b364cd886])) (.tip ([0xb99b364cd886]))) (.fork (.tip ([0x6d9b364cd886]))
    (.tip ([0x759ae64cd886])))) (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0x759b364cd886])))
    (.tip ([0x759b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d99d64cd886])) (.tip
    ([0xb99b364cd886]))) (.fork (.tip ([0x759b364cd886])) (.tip ([0xcd9a864cd886])))) (.fork (.fork
    (.tip ([0xb99b364cd886])) (.tip ([0xa99a864cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x759aa64cd886]))))) (.fork (.fork (.fork (.tip ([0xa99b364cd886])) (.tip ([0x6d9b364cd886])))
    (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xb99b364cd886])))) (.fork (.fork (.tip
    ([0x6d9ae64cd886])) (.tip ([0xa19b364cd886]))) (.tip ([0xcd99b64cd886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x759ae64cd886])) (.tip ([0x6d9b364cd886]))) (.fork (.tip
    ([0xb99b364cd886])) (.tip ([0x759ae64cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0xa99b364cd886]))) (.fork (.tip ([0x6d9a864cd886])) (.tip ([0xcd9aa64cd886]))))) (.fork (.fork
    (.fork (.tip ([0xcd99d64cd886])) (.tip ([0x759b364cd886]))) (.fork (.tip ([0x6d9b364cd886]))
    (.tip ([0xa99ae64cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xcd9a864cd886])))
    (.tip ([0x6d9b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0xcd99b64cd886]))) (.fork (.tip ([0xcd99b64cd886])) (.tip ([0xcd9aa64cd886])))) (.fork (.fork
    (.tip ([0x759b364cd886])) (.tip ([0xb99b364cd886]))) (.tip ([0x6d9b364cd886])))) (.fork (.fork
    (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xcd9ae64cd886]))) (.fork (.tip ([0x6d9b364cd886]))
    (.tip ([0x6d9ae64cd886])))) (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xcd9ae64cd886])))
    (.tip ([0x6d9b364cd886])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xcd99b64cd886])) (.tip ([0xcd99d64cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x6d9a864cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xcd9a864cd886]))) (.fork
    (.tip ([0xa19ae64cd886])) (.tip ([0xcd9ae64cd886]))))) (.fork (.fork (.fork (.tip
    ([0x6d9ae64cd886])) (.tip ([0xa19b364cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x759b364cd886])))) (.fork (.fork (.tip ([0xcd9ae64cd886])) (.tip ([0x6d9ae64cd886]))) (.tip
    ([0xb99b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x6d9b364cd886]))) (.fork (.tip ([0x759b364cd886])) (.tip ([0xcd9ae64cd886])))) (.fork (.fork
    (.tip ([0xb99b364cd886])) (.tip ([0xcd9ae64cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x759ae64cd886]))))) (.fork (.fork (.fork (.tip ([0xa99b364cd886])) (.tip ([0x6d9b364cd886])))
    (.fork (.tip ([0xcd99d64cd886])) (.tip ([0x759b364cd886])))) (.fork (.fork (.tip
    ([0x6d9aa64cd886])) (.tip ([0x6d9a864cd886]))) (.tip ([0xb99b364cd886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0xcd99b64cd886])) (.tip ([0x6d9aa64cd886]))) (.fork (.tip
    ([0xa19b364cd886])) (.tip ([0x6d9ae64cd886])))) (.fork (.fork (.tip ([0xa99ae64cd886])) (.tip
    ([0x6d9b364cd886]))) (.fork (.tip ([0xa99ae64cd886])) (.tip ([0xcd9a864cd886]))))) (.fork (.fork
    (.fork (.tip ([0xa99b364cd886])) (.tip ([0xb99b364cd886]))) (.fork (.tip ([0x6d9b364cd886]))
    (.tip ([0xa99ae64cd886])))) (.fork (.fork (.tip ([0xb99b364cd886])) (.tip ([0xcd9ae64cd886])))
    (.tip ([0xcd99b64cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0xb99b364cd886]))) (.fork (.tip ([0xa19ae64cd886])) (.tip ([0xcd9aa64cd886])))) (.fork (.fork
    (.tip ([0x6d9b364cd886])) (.tip ([0xcd9ae64cd886]))) (.tip ([0x6d9b364cd886])))) (.fork (.fork
    (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xcd99b64cd886]))) (.fork (.tip ([0x6d9b364cd886]))
    (.tip ([0xcd9ae64cd886])))) (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xcd9ae64cd886])))
    (.tip ([0x6d9b364cd886]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6d9b364cd886])) (.tip ([0xb99b364cd886]))) (.fork (.tip ([0xb99b364cd886])) (.tip
    ([0xcd9ae64cd886])))) (.fork (.fork (.tip ([0x6d99d64cd886])) (.tip ([0x6d9a864cd886]))) (.fork
    (.tip ([0xcd9ae64cd886])) (.tip ([0xa99ae64cd886]))))) (.fork (.fork (.fork (.tip
    ([0x6d9b364cd886])) (.tip ([0xa19ae64cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x759b364cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xb99b364cd886]))) (.tip
    ([0xcd99b64cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0xb99b364cd886]))) (.fork (.tip ([0xa19b364cd886])) (.tip ([0xcd9a864cd886])))) (.fork (.fork
    (.tip ([0xb99b364cd886])) (.tip ([0xcd9ae64cd886]))) (.fork (.tip ([0xb99b364cd886])) (.tip
    ([0x759ae64cd886]))))) (.fork (.fork (.fork (.tip ([0xcd99d64cd886])) (.tip ([0xcd99b64cd886])))
    (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xb99b364cd886])))) (.fork (.fork (.tip
    ([0x6d9ae64cd886])) (.tip ([0xcd9ae64cd886]))) (.tip ([0xcd99b64cd886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0x6d9ae64cd886]))) (.fork (.tip
    ([0x6d9b364cd886])) (.tip ([0xcd9ae64cd886])))) (.fork (.fork (.tip ([0x6d9aa64cd886])) (.tip
    ([0xcd9ae64cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip ([0x759ae64cd886]))))) (.fork (.fork
    (.fork (.tip ([0xb99b364cd886])) (.tip ([0xa19b364cd886]))) (.fork (.tip ([0x759b364cd886]))
    (.tip ([0x759b364cd886])))) (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0x6d9b364cd886])))
    (.tip ([0x6d9b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0xcd99b64cd886]))) (.fork (.tip ([0xcd99b64cd886])) (.tip ([0x759b364cd886])))) (.fork (.fork
    (.tip ([0xcd99b64cd886])) (.tip ([0x6d9b364cd886]))) (.tip ([0x6d9b364cd886])))) (.fork (.fork
    (.fork (.tip ([0x6d99d64cd886])) (.tip ([0xcd9ae64cd886]))) (.fork (.tip ([0x6d9b364cd886]))
    (.tip ([0x6d9ae64cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0x759b364cd886])))
    (.tip ([0x6d9b364cd886]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xcd99b64cd886])) (.tip ([0x6d9b364cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x6d9a864cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xcd9ae64cd886]))) (.fork
    (.tip ([0xa19ae64cd886])) (.tip ([0xcd9aa64cd886]))))) (.fork (.fork (.fork (.tip
    ([0x6d99d64cd886])) (.tip ([0xb99b364cd886]))) (.fork (.tip ([0xcd9ae64cd886])) (.tip
    ([0x759b364cd886])))) (.fork (.fork (.tip ([0xcd99b64cd886])) (.tip ([0x6d9ae64cd886]))) (.tip
    ([0xb99b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x6d9b364cd886]))) (.fork (.tip ([0x759b364cd886])) (.tip ([0x759ae64cd886])))) (.fork (.fork
    (.tip ([0x6d9b364cd886])) (.tip ([0xcd9a864cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x759aa64cd886]))))) (.fork (.fork (.fork (.tip ([0xcd9ae64cd886])) (.tip ([0xa19b364cd886])))
    (.fork (.tip ([0xcd9ae64cd886])) (.tip ([0x759ae64cd886])))) (.fork (.fork (.tip
    ([0x6d9ae64cd886])) (.tip ([0x6d9ae64cd886]))) (.tip ([0xcd99b64cd886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0x6d99d64cd886]))) (.fork (.tip
    ([0xa19ae64cd886])) (.tip ([0xcd9ae64cd886])))) (.fork (.fork (.tip ([0xa99b364cd886])) (.tip
    ([0x6d9b364cd886]))) (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xcd9ae64cd886]))))) (.fork (.fork
    (.fork (.tip ([0xa99b364cd886])) (.tip ([0x759b364cd886]))) (.fork (.tip ([0x6d9b364cd886]))
    (.tip ([0xa99b364cd886])))) (.fork (.fork (.tip ([0xb99b364cd886])) (.tip ([0xcd9aa64cd886])))
    (.tip ([0xcd99b64cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0xcd9ae64cd886]))) (.fork (.tip ([0xa19b364cd886])) (.tip ([0xcd9a864cd886])))) (.fork (.fork
    (.tip ([0xb99b364cd886])) (.tip ([0xcd9ae64cd886]))) (.tip ([0x6d9b364cd886])))) (.fork (.fork
    (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xcd99b64cd886]))) (.fork (.tip ([0x6d9b364cd886]))
    (.tip ([0xcd9a864cd886])))) (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xcd9a864cd886])))
    (.tip ([0x6d9b364cd886]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6d9b364cd886])) (.tip ([0xcd99d64cd886]))) (.fork (.tip ([0xb99b364cd886])) (.tip
    ([0xcd9a864cd886])))) (.fork (.fork (.tip ([0x6d99d64cd886])) (.tip ([0x6d9ae64cd886]))) (.fork
    (.tip ([0xcd9a864cd886])) (.tip ([0xa99ae64cd886]))))) (.fork (.fork (.fork (.tip
    ([0xa99ae64cd886])) (.tip ([0xa19b364cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x759b364cd886])))) (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xb99b364cd886]))) (.tip
    ([0x759b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0xa19b364cd886]))) (.fork (.tip ([0xb99b364cd886])) (.tip ([0xcd9ae64cd886])))) (.fork (.fork
    (.tip ([0xa19b364cd886])) (.tip ([0xa99ae64cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x759aa64cd886]))))) (.fork (.fork (.fork (.tip ([0x759b364cd886])) (.tip ([0x6d9b364cd886])))
    (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xa99b364cd886])))) (.fork (.fork (.tip
    ([0x6d9a864cd886])) (.tip ([0xcd9ae64cd886]))) (.tip ([0xcd9ae64cd886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0xb99b364cd886])) (.tip ([0x6d9b364cd886]))) (.fork (.tip
    ([0xb99b364cd886])) (.tip ([0xa99ae64cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x6d9aa64cd886]))) (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0x759ae64cd886]))))) (.fork (.fork
    (.fork (.tip ([0xcd99d64cd886])) (.tip ([0xb99b364cd886]))) (.fork (.tip ([0x6d9ae64cd886]))
    (.tip ([0xa99b364cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0x6d9b364cd886])))
    (.tip ([0x6d9b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d99d64cd886])) (.tip
    ([0xcd99b64cd886]))) (.fork (.tip ([0xa99b364cd886])) (.tip ([0x759b364cd886])))) (.fork (.fork
    (.tip ([0xa99b364cd886])) (.tip ([0xb99b364cd886]))) (.tip ([0x6d9b364cd886])))) (.fork (.fork
    (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xcd9a864cd886]))) (.fork (.tip ([0x6d9b364cd886]))
    (.tip ([0x6d9ae64cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xcd9ae64cd886])))
    (.tip ([0x6d9b364cd886])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xcd9ae64cd886])) (.tip ([0xb99b364cd886]))) (.fork (.tip ([0x759aa64cd886])) (.tip
    ([0xb99b364cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xcd9ae64cd886]))) (.fork
    (.tip ([0xcd99b64cd886])) (.tip ([0xcd9a864cd886]))))) (.fork (.fork (.fork (.tip
    ([0x759ae64cd886])) (.tip ([0xb99b364cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x759b364cd886])))) (.fork (.fork (.tip ([0xcd9ae64cd886])) (.tip ([0x759ae64cd886]))) (.tip
    ([0xb99b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip
    ([0x6d9b364cd886]))) (.fork (.tip ([0xb99b364cd886])) (.tip ([0xcd9a864cd886])))) (.fork (.fork
    (.tip ([0xb99b364cd886])) (.tip ([0xcd9aa64cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0x759a864cd886]))))) (.fork (.fork (.fork (.tip ([0xb99b364cd886])) (.tip ([0x6d9b364cd886])))
    (.fork (.tip ([0x6d9b364cd886])) (.tip ([0x759ae64cd886])))) (.fork (.fork (.tip
    ([0x6d9a864cd886])) (.tip ([0xcd9a864cd886]))) (.tip ([0xcd99b64cd886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xb99b364cd886]))) (.fork (.tip
    ([0xa19b364cd886])) (.tip ([0x6d9a864cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0xb99b364cd886]))) (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xcd9ae64cd886]))))) (.fork (.fork
    (.fork (.tip ([0xa99ae64cd886])) (.tip ([0x759b364cd886]))) (.fork (.tip ([0x6d9ae64cd886]))
    (.tip ([0xa99b364cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xcd9ae64cd886])))
    (.tip ([0x6d9b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0xcd9ae64cd886]))) (.fork (.tip ([0xb99b364cd886])) (.tip ([0xcd9ae64cd886])))) (.fork (.fork
    (.tip ([0x759b364cd886])) (.tip ([0xcd9ae64cd886]))) (.tip ([0x6d9b364cd886])))) (.fork (.fork
    (.fork (.tip ([0x6d99d64cd886])) (.tip ([0xcd9a864cd886]))) (.fork (.tip ([0x6d9ae64cd886]))
    (.tip ([0xcd9ae64cd886])))) (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0xcd9a864cd886])))
    (.tip ([0x6d9b364cd886]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6d9ae64cd886])) (.tip ([0xcd99d64cd886]))) (.fork (.tip ([0xb99b364cd886])) (.tip
    ([0xcd9ae64cd886])))) (.fork (.fork (.tip ([0x6d99d64cd886])) (.tip ([0x6d9ae64cd886]))) (.fork
    (.tip ([0xcd9ae64cd886])) (.tip ([0xa19ae64cd886]))))) (.fork (.fork (.fork (.tip
    ([0x6d9b364cd886])) (.tip ([0xb99b364cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0xa99b364cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xcd9ae64cd886]))) (.tip
    ([0xcd99b64cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip
    ([0xcd9ae64cd886]))) (.fork (.tip ([0xb99b364cd886])) (.tip ([0xcd9ae64cd886])))) (.fork (.fork
    (.tip ([0xb99b364cd886])) (.tip ([0xcd9ae64cd886]))) (.fork (.tip ([0xb99b364cd886])) (.tip
    ([0x759a864cd886]))))) (.fork (.fork (.fork (.tip ([0xcd9aa64cd886])) (.tip ([0xcd9ae64cd886])))
    (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xa99b364cd886])))) (.fork (.fork (.tip
    ([0x6d9ae64cd886])) (.tip ([0xcd9aa64cd886]))) (.tip ([0x6d9b364cd886])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0xcd99b64cd886])) (.tip ([0x6d9ae64cd886]))) (.fork (.tip
    ([0x6d9b364cd886])) (.tip ([0x759ae64cd886])))) (.fork (.fork (.tip ([0x6d9aa64cd886])) (.tip
    ([0xcd9a864cd886]))) (.fork (.tip ([0x6d9b364cd886])) (.tip ([0x759a864cd886]))))) (.fork (.fork
    (.fork (.tip ([0xcd99b64cd886])) (.tip ([0xa19b364cd886]))) (.fork (.tip ([0xcd99d64cd886]))
    (.tip ([0x759ae64cd886])))) (.fork (.fork (.tip ([0x6d9ae64cd886])) (.tip ([0x6d9b364cd886])))
    (.tip ([0x759b364cd886]))))) (.fork (.fork (.fork (.fork (.tip ([0x6d99d64cd886])) (.tip
    ([0xcd99b64cd886]))) (.fork (.tip ([0xcd9ae64cd886])) (.tip ([0x759b364cd886])))) (.fork (.fork
    (.tip ([0xcd99b64cd886])) (.tip ([0x6d9b364cd886]))) (.tip ([0x6d9b364cd886])))) (.fork (.fork
    (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xcd9aa64cd886]))) (.fork (.tip ([0x6d9aa64cd886]))
    (.tip ([0x6d9ae64cd886])))) (.fork (.fork (.tip ([0x6d9b364cd886])) (.tip ([0xcd9a864cd886])))
    (.tip ([0x6d9b364cd886])))))))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 0) (.tip 1401)) (.fork (.tip 688) (.tip 2119))) (.fork (.fork (.tip 353) (.tip 1765))
    (.fork (.tip 1044) (.tip 2472)))) (.fork (.fork (.fork (.tip 179) (.tip 1579)) (.fork (.tip 868)
    (.tip 2293))) (.fork (.fork (.tip 525) (.tip 1944)) (.tip 1215)))) (.fork (.fork (.fork (.fork
    (.tip 90) (.tip 1488)) (.fork (.tip 774) (.tip 2203))) (.fork (.fork (.tip 432) (.tip 1852))
    (.fork (.tip 1129) (.tip 2559)))) (.fork (.fork (.fork (.tip 266) (.tip 1673)) (.fork (.tip 957)
    (.tip 2382))) (.fork (.fork (.tip 610) (.tip 2028)) (.tip 1309))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 46) (.tip 1448)) (.fork (.tip 730) (.tip 2162))) (.fork (.fork (.tip 391) (.tip
    1809)) (.fork (.tip 1089) (.tip 2515)))) (.fork (.fork (.fork (.tip 221) (.tip 1625)) (.fork
    (.tip 913) (.tip 2338))) (.fork (.fork (.tip 569) (.tip 1982)) (.tip 1262)))) (.fork (.fork
    (.fork (.fork (.tip 136) (.tip 1531)) (.fork (.tip 822) (.tip 2248))) (.fork (.fork (.tip 477)
    (.tip 1897)) (.fork (.tip 1170) (.tip 2597)))) (.fork (.fork (.fork (.tip 314) (.tip 1717))
    (.fork (.tip 1003) (.tip 2428))) (.fork (.fork (.tip 648) (.tip 2071)) (.tip 1357)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 24) (.tip 1424)) (.fork (.tip 707) (.tip 2138))) (.fork
    (.fork (.tip 373) (.tip 1789)) (.fork (.tip 1065) (.tip 2496)))) (.fork (.fork (.fork (.tip 199)
    (.tip 1602)) (.fork (.tip 891) (.tip 2316))) (.fork (.fork (.tip 549) (.tip 1960)) (.tip
    1238)))) (.fork (.fork (.fork (.fork (.tip 113) (.tip 1508)) (.fork (.tip 798) (.tip 2224)))
    (.fork (.fork (.tip 453) (.tip 1876)) (.fork (.tip 1149) (.tip 2578)))) (.fork (.fork (.fork
    (.tip 290) (.tip 1695)) (.fork (.tip 981) (.tip 2404))) (.fork (.fork (.tip 628) (.tip 2047))
    (.tip 1333))))) (.fork (.fork (.fork (.fork (.fork (.tip 68) (.tip 1468)) (.fork (.tip 751)
    (.tip 2184))) (.fork (.fork (.tip 413) (.tip 1829)) (.fork (.tip 1109) (.tip 2538)))) (.fork
    (.fork (.fork (.tip 242) (.tip 1649)) (.fork (.tip 934) (.tip 2360))) (.fork (.fork (.tip 591)
    (.tip 2006)) (.tip 1286)))) (.fork (.fork (.fork (.fork (.tip 159) (.tip 1555)) (.fork (.tip
    845) (.tip 2270))) (.fork (.fork (.tip 501) (.tip 1921)) (.tip 1193))) (.fork (.fork (.fork
    (.tip 334) (.tip 1741)) (.fork (.tip 1025) (.tip 2452))) (.fork (.fork (.tip 668) (.tip 2095))
    (.tip 1379))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 12) (.tip 1412)) (.fork
    (.tip 698) (.tip 2129))) (.fork (.fork (.tip 363) (.tip 1777)) (.fork (.tip 1054) (.tip 2484))))
    (.fork (.fork (.fork (.tip 189) (.tip 1591)) (.fork (.tip 880) (.tip 2304))) (.fork (.fork (.tip
    537) (.tip 1952)) (.tip 1226)))) (.fork (.fork (.fork (.fork (.tip 102) (.tip 1498)) (.fork
    (.tip 786) (.tip 2212))) (.fork (.fork (.tip 442) (.tip 1864)) (.fork (.tip 1139) (.tip 2569))))
    (.fork (.fork (.fork (.tip 278) (.tip 1684)) (.fork (.tip 969) (.tip 2393))) (.fork (.fork (.tip
    619) (.tip 2037)) (.tip 1321))))) (.fork (.fork (.fork (.fork (.fork (.tip 57) (.tip 1458))
    (.fork (.tip 740) (.tip 2174))) (.fork (.fork (.tip 402) (.tip 1819)) (.fork (.tip 1099) (.tip
    2526)))) (.fork (.fork (.fork (.tip 232) (.tip 1637)) (.fork (.tip 924) (.tip 2349))) (.fork
    (.fork (.tip 579) (.tip 1994)) (.tip 1274)))) (.fork (.fork (.fork (.fork (.tip 147) (.tip
    1543)) (.fork (.tip 834) (.tip 2258))) (.fork (.fork (.tip 489) (.tip 1909)) (.tip 1182)))
    (.fork (.fork (.fork (.tip 325) (.tip 1729)) (.fork (.tip 1014) (.tip 2440))) (.fork (.fork
    (.tip 659) (.tip 2083)) (.tip 1368)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 36)
    (.tip 1436)) (.fork (.tip 718) (.tip 2150))) (.fork (.fork (.tip 382) (.tip 1799)) (.fork (.tip
    1077) (.tip 2505)))) (.fork (.fork (.fork (.tip 210) (.tip 1614)) (.fork (.tip 902) (.tip
    2327))) (.fork (.fork (.tip 559) (.tip 1970)) (.tip 1250)))) (.fork (.fork (.fork (.fork (.tip
    124) (.tip 1519)) (.fork (.tip 810) (.tip 2236))) (.fork (.fork (.tip 465) (.tip 1885)) (.fork
    (.tip 1159) (.tip 2587)))) (.fork (.fork (.fork (.tip 302) (.tip 1706)) (.fork (.tip 992) (.tip
    2416))) (.fork (.fork (.tip 638) (.tip 2059)) (.tip 1345))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 78) (.tip 1480)) (.fork (.tip 762) (.tip 2192))) (.fork (.fork (.tip 424) (.tip 1840))
    (.fork (.tip 1119) (.tip 2549)))) (.fork (.fork (.fork (.tip 254) (.tip 1661)) (.fork (.tip 945)
    (.tip 2371))) (.fork (.fork (.tip 601) (.tip 2018)) (.tip 1298)))) (.fork (.fork (.fork (.fork
    (.tip 170) (.tip 1567)) (.fork (.tip 857) (.tip 2282))) (.fork (.fork (.tip 513) (.tip 1933))
    (.tip 1204))) (.fork (.fork (.fork (.tip 344) (.tip 1753)) (.fork (.tip 1035) (.tip 2462)))
    (.fork (.fork (.tip 678) (.tip 2107)) (.tip 1390)))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 6) (.tip 1407)) (.fork (.tip 693) (.tip 2125))) (.fork (.fork (.tip
    358) (.tip 1771)) (.fork (.tip 1049) (.tip 2478)))) (.fork (.fork (.fork (.tip 184) (.tip 1585))
    (.fork (.tip 874) (.tip 2299))) (.fork (.fork (.tip 531) (.tip 1948)) (.tip 1221)))) (.fork
    (.fork (.fork (.fork (.tip 96) (.tip 1493)) (.fork (.tip 780) (.tip 2208))) (.fork (.fork (.tip
    437) (.tip 1858)) (.fork (.tip 1134) (.tip 2564)))) (.fork (.fork (.fork (.tip 272) (.tip 1678))
    (.fork (.tip 963) (.tip 2388))) (.fork (.fork (.tip 615) (.tip 2032)) (.tip 1315))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 51) (.tip 1454)) (.fork (.tip 735) (.tip 2168))) (.fork (.fork
    (.tip 396) (.tip 1814)) (.fork (.tip 1094) (.tip 2520)))) (.fork (.fork (.fork (.tip 226) (.tip
    1631)) (.fork (.tip 918) (.tip 2343))) (.fork (.fork (.tip 574) (.tip 1988)) (.tip 1268))))
    (.fork (.fork (.fork (.fork (.tip 142) (.tip 1537)) (.fork (.tip 828) (.tip 2253))) (.fork
    (.fork (.tip 483) (.tip 1903)) (.tip 1176))) (.fork (.fork (.fork (.tip 320) (.tip 1723)) (.fork
    (.tip 1009) (.tip 2434))) (.fork (.fork (.tip 654) (.tip 2077)) (.tip 1363)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 30) (.tip 1430)) (.fork (.tip 712) (.tip 2144))) (.fork (.fork
    (.tip 378) (.tip 1794)) (.fork (.tip 1071) (.tip 2501)))) (.fork (.fork (.fork (.tip 205) (.tip
    1608)) (.fork (.tip 897) (.tip 2321))) (.fork (.fork (.tip 554) (.tip 1965)) (.tip 1244))))
    (.fork (.fork (.fork (.fork (.tip 118) (.tip 1513)) (.fork (.tip 804) (.tip 2230))) (.fork
    (.fork (.tip 459) (.tip 1880)) (.fork (.tip 1154) (.tip 2582)))) (.fork (.fork (.fork (.tip 296)
    (.tip 1700)) (.fork (.tip 986) (.tip 2410))) (.fork (.fork (.tip 633) (.tip 2053)) (.tip
    1339))))) (.fork (.fork (.fork (.fork (.fork (.tip 72) (.tip 1474)) (.fork (.tip 756) (.tip
    2188))) (.fork (.fork (.tip 418) (.tip 1835)) (.fork (.tip 1114) (.tip 2544)))) (.fork (.fork
    (.fork (.tip 248) (.tip 1655)) (.fork (.tip 940) (.tip 2365))) (.fork (.fork (.tip 596) (.tip
    2012)) (.tip 1292)))) (.fork (.fork (.fork (.fork (.tip 165) (.tip 1561)) (.fork (.tip 851)
    (.tip 2276))) (.fork (.fork (.tip 507) (.tip 1927)) (.tip 1199))) (.fork (.fork (.fork (.tip
    339) (.tip 1747)) (.fork (.tip 1030) (.tip 2457))) (.fork (.fork (.tip 673) (.tip 2101)) (.tip
    1384))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 18) (.tip 1418)) (.fork (.tip
    703) (.tip 2133))) (.fork (.fork (.tip 368) (.tip 1783)) (.fork (.tip 1059) (.tip 2490))))
    (.fork (.fork (.fork (.tip 194) (.tip 1597)) (.fork (.tip 886) (.tip 2310))) (.fork (.fork (.tip
    543) (.tip 1956)) (.tip 1232)))) (.fork (.fork (.fork (.fork (.tip 108) (.tip 1503)) (.fork
    (.tip 792) (.tip 2218))) (.fork (.fork (.tip 447) (.tip 1870)) (.fork (.tip 1144) (.tip 2574))))
    (.fork (.fork (.fork (.tip 284) (.tip 1689)) (.fork (.tip 975) (.tip 2399))) (.fork (.fork (.tip
    624) (.tip 2041)) (.tip 1327))))) (.fork (.fork (.fork (.fork (.fork (.tip 63) (.tip 1462))
    (.fork (.tip 746) (.tip 2179))) (.fork (.fork (.tip 407) (.tip 1824)) (.fork (.tip 1104) (.tip
    2532)))) (.fork (.fork (.fork (.tip 237) (.tip 1643)) (.fork (.tip 929) (.tip 2354))) (.fork
    (.fork (.tip 585) (.tip 2000)) (.tip 1280)))) (.fork (.fork (.fork (.fork (.tip 153) (.tip
    1549)) (.fork (.tip 839) (.tip 2264))) (.fork (.fork (.tip 495) (.tip 1915)) (.tip 1187)))
    (.fork (.fork (.fork (.tip 330) (.tip 1735)) (.fork (.tip 1020) (.tip 2446))) (.fork (.fork
    (.tip 664) (.tip 2089)) (.tip 1373)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 42)
    (.tip 1442)) (.fork (.tip 724) (.tip 2156))) (.fork (.fork (.tip 387) (.tip 1804)) (.fork (.tip
    1083) (.tip 2510)))) (.fork (.fork (.fork (.tip 216) (.tip 1619)) (.fork (.tip 907) (.tip
    2333))) (.fork (.fork (.tip 564) (.tip 1976)) (.tip 1256)))) (.fork (.fork (.fork (.fork (.tip
    130) (.tip 1525)) (.fork (.tip 816) (.tip 2242))) (.fork (.fork (.tip 471) (.tip 1891)) (.fork
    (.tip 1164) (.tip 2592)))) (.fork (.fork (.fork (.tip 308) (.tip 1711)) (.fork (.tip 997) (.tip
    2422))) (.fork (.fork (.tip 643) (.tip 2065)) (.tip 1351))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 84) (.tip 1484)) (.fork (.tip 768) (.tip 2198))) (.fork (.fork (.tip 428) (.tip 1846))
    (.fork (.tip 1124) (.tip 2554)))) (.fork (.fork (.fork (.tip 260) (.tip 1667)) (.fork (.tip 951)
    (.tip 2377))) (.fork (.fork (.tip 605) (.tip 2023)) (.tip 1304)))) (.fork (.fork (.fork (.fork
    (.tip 175) (.tip 1573)) (.fork (.tip 862) (.tip 2288))) (.fork (.fork (.tip 519) (.tip 1939))
    (.tip 1210))) (.fork (.fork (.fork (.tip 348) (.tip 1759)) (.fork (.tip 1040) (.tip 2467)))
    (.fork (.fork (.tip 683) (.tip 2113)) (.tip 1396))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 3) (.tip 1404)) (.fork (.tip 690) (.tip 2122))) (.fork (.fork
    (.tip 355) (.tip 1768)) (.fork (.tip 1047) (.tip 2475)))) (.fork (.fork (.fork (.tip 182) (.tip
    1582)) (.fork (.tip 871) (.tip 2296))) (.fork (.fork (.tip 528) (.tip 1946)) (.tip 1218))))
    (.fork (.fork (.fork (.fork (.tip 93) (.tip 1490)) (.fork (.tip 777) (.tip 2205))) (.fork (.fork
    (.tip 435) (.tip 1855)) (.fork (.tip 1131) (.tip 2562)))) (.fork (.fork (.fork (.tip 269) (.tip
    1675)) (.fork (.tip 960) (.tip 2385))) (.fork (.fork (.tip 612) (.tip 2030)) (.tip 1312)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 48) (.tip 1451)) (.fork (.tip 733) (.tip 2165))) (.fork
    (.fork (.tip 393) (.tip 1811)) (.fork (.tip 1092) (.tip 2518)))) (.fork (.fork (.fork (.tip 223)
    (.tip 1628)) (.fork (.tip 916) (.tip 2341))) (.fork (.fork (.tip 572) (.tip 1985)) (.tip
    1265)))) (.fork (.fork (.fork (.fork (.tip 139) (.tip 1534)) (.fork (.tip 825) (.tip 2250)))
    (.fork (.fork (.tip 480) (.tip 1900)) (.fork (.tip 1173) (.tip 2600)))) (.fork (.fork (.fork
    (.tip 317) (.tip 1720)) (.fork (.tip 1006) (.tip 2431))) (.fork (.fork (.tip 651) (.tip 2074))
    (.tip 1360)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 27) (.tip 1427)) (.fork (.tip
    709) (.tip 2141))) (.fork (.fork (.tip 375) (.tip 1792)) (.fork (.tip 1068) (.tip 2499))))
    (.fork (.fork (.fork (.tip 202) (.tip 1605)) (.fork (.tip 894) (.tip 2319))) (.fork (.fork (.tip
    552) (.tip 1962)) (.tip 1241)))) (.fork (.fork (.fork (.fork (.tip 116) (.tip 1510)) (.fork
    (.tip 801) (.tip 2227))) (.fork (.fork (.tip 456) (.tip 1878)) (.fork (.tip 1151) (.tip 2580))))
    (.fork (.fork (.fork (.tip 293) (.tip 1697)) (.fork (.tip 983) (.tip 2407))) (.fork (.fork (.tip
    631) (.tip 2050)) (.tip 1336))))) (.fork (.fork (.fork (.fork (.fork (.tip 70) (.tip 1471))
    (.fork (.tip 753) (.tip 2186))) (.fork (.fork (.tip 415) (.tip 1832)) (.fork (.tip 1112) (.tip
    2541)))) (.fork (.fork (.fork (.tip 245) (.tip 1652)) (.fork (.tip 937) (.tip 2363))) (.fork
    (.fork (.tip 593) (.tip 2009)) (.tip 1289)))) (.fork (.fork (.fork (.fork (.tip 162) (.tip
    1558)) (.fork (.tip 848) (.tip 2273))) (.fork (.fork (.tip 504) (.tip 1924)) (.tip 1196)))
    (.fork (.fork (.fork (.tip 337) (.tip 1744)) (.fork (.tip 1027) (.tip 2455))) (.fork (.fork
    (.tip 671) (.tip 2098)) (.tip 1381))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    15) (.tip 1415)) (.fork (.tip 700) (.tip 2131))) (.fork (.fork (.tip 365) (.tip 1780)) (.fork
    (.tip 1057) (.tip 2487)))) (.fork (.fork (.fork (.tip 192) (.tip 1594)) (.fork (.tip 883) (.tip
    2307))) (.fork (.fork (.tip 540) (.tip 1954)) (.tip 1229)))) (.fork (.fork (.fork (.fork (.tip
    105) (.tip 1500)) (.fork (.tip 789) (.tip 2215))) (.fork (.fork (.tip 444) (.tip 1867)) (.fork
    (.tip 1141) (.tip 2572)))) (.fork (.fork (.fork (.tip 281) (.tip 1686)) (.fork (.tip 972) (.tip
    2396))) (.fork (.fork (.tip 622) (.tip 2039)) (.tip 1324))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 60) (.tip 1460)) (.fork (.tip 743) (.tip 2177))) (.fork (.fork (.tip 405) (.tip 1821))
    (.fork (.tip 1102) (.tip 2529)))) (.fork (.fork (.fork (.tip 234) (.tip 1640)) (.fork (.tip 926)
    (.tip 2352))) (.fork (.fork (.tip 582) (.tip 1997)) (.tip 1277)))) (.fork (.fork (.fork (.fork
    (.tip 150) (.tip 1546)) (.fork (.tip 837) (.tip 2261))) (.fork (.fork (.tip 492) (.tip 1912))
    (.tip 1184))) (.fork (.fork (.fork (.tip 327) (.tip 1732)) (.fork (.tip 1017) (.tip 2443)))
    (.fork (.fork (.tip 662) (.tip 2086)) (.tip 1370)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 39) (.tip 1439)) (.fork (.tip 721) (.tip 2153))) (.fork (.fork (.tip 385) (.tip 1802))
    (.fork (.tip 1080) (.tip 2508)))) (.fork (.fork (.fork (.tip 213) (.tip 1617)) (.fork (.tip 904)
    (.tip 2330))) (.fork (.fork (.tip 561) (.tip 1973)) (.tip 1253)))) (.fork (.fork (.fork (.fork
    (.tip 127) (.tip 1522)) (.fork (.tip 813) (.tip 2239))) (.fork (.fork (.tip 468) (.tip 1888))
    (.fork (.tip 1161) (.tip 2590)))) (.fork (.fork (.fork (.tip 305) (.tip 1708)) (.fork (.tip 995)
    (.tip 2419))) (.fork (.fork (.tip 641) (.tip 2062)) (.tip 1348))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 81) (.tip 1482)) (.fork (.tip 765) (.tip 2195))) (.fork (.fork (.tip 426) (.tip
    1843)) (.fork (.tip 1121) (.tip 2552)))) (.fork (.fork (.fork (.tip 257) (.tip 1664)) (.fork
    (.tip 948) (.tip 2374))) (.fork (.fork (.tip 603) (.tip 2020)) (.tip 1301)))) (.fork (.fork
    (.fork (.fork (.tip 172) (.tip 1570)) (.fork (.tip 859) (.tip 2285))) (.fork (.fork (.tip 516)
    (.tip 1936)) (.tip 1207))) (.fork (.fork (.fork (.tip 346) (.tip 1756)) (.fork (.tip 1037) (.tip
    2465))) (.fork (.fork (.tip 680) (.tip 2110)) (.tip 1393)))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 9) (.tip 1409)) (.fork (.tip 695) (.tip 2127))) (.fork (.fork
    (.tip 360) (.tip 1774)) (.fork (.tip 1052) (.tip 2481)))) (.fork (.fork (.fork (.tip 187) (.tip
    1588)) (.fork (.tip 877) (.tip 2301))) (.fork (.fork (.tip 534) (.tip 1950)) (.tip 1223))))
    (.fork (.fork (.fork (.fork (.tip 99) (.tip 1495)) (.fork (.tip 783) (.tip 2210))) (.fork (.fork
    (.tip 439) (.tip 1861)) (.fork (.tip 1136) (.tip 2567)))) (.fork (.fork (.fork (.tip 275) (.tip
    1681)) (.fork (.tip 966) (.tip 2391))) (.fork (.fork (.tip 617) (.tip 2035)) (.tip 1318)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 54) (.tip 1456)) (.fork (.tip 738) (.tip 2171))) (.fork
    (.fork (.tip 399) (.tip 1816)) (.fork (.tip 1097) (.tip 2523)))) (.fork (.fork (.fork (.tip 229)
    (.tip 1634)) (.fork (.tip 921) (.tip 2346))) (.fork (.fork (.tip 576) (.tip 1991)) (.tip
    1271)))) (.fork (.fork (.fork (.fork (.tip 144) (.tip 1540)) (.fork (.tip 831) (.tip 2255)))
    (.fork (.fork (.tip 486) (.tip 1906)) (.tip 1179))) (.fork (.fork (.fork (.tip 322) (.tip 1726))
    (.fork (.tip 1011) (.tip 2437))) (.fork (.fork (.tip 657) (.tip 2080)) (.tip 1365)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 1433)) (.fork (.tip 715) (.tip 2147))) (.fork
    (.fork (.tip 380) (.tip 1797)) (.fork (.tip 1074) (.tip 2503)))) (.fork (.fork (.fork (.tip 208)
    (.tip 1611)) (.fork (.tip 899) (.tip 2324))) (.fork (.fork (.tip 557) (.tip 1967)) (.tip
    1247)))) (.fork (.fork (.fork (.fork (.tip 121) (.tip 1516)) (.fork (.tip 807) (.tip 2233)))
    (.fork (.fork (.tip 462) (.tip 1883)) (.fork (.tip 1156) (.tip 2585)))) (.fork (.fork (.fork
    (.tip 299) (.tip 1703)) (.fork (.tip 989) (.tip 2413))) (.fork (.fork (.tip 636) (.tip 2056))
    (.tip 1342))))) (.fork (.fork (.fork (.fork (.fork (.tip 75) (.tip 1477)) (.fork (.tip 759)
    (.tip 2190))) (.fork (.fork (.tip 421) (.tip 1838)) (.fork (.tip 1117) (.tip 2547)))) (.fork
    (.fork (.fork (.tip 251) (.tip 1658)) (.fork (.tip 943) (.tip 2368))) (.fork (.fork (.tip 598)
    (.tip 2015)) (.tip 1295)))) (.fork (.fork (.fork (.fork (.tip 168) (.tip 1564)) (.fork (.tip
    854) (.tip 2279))) (.fork (.fork (.tip 510) (.tip 1930)) (.tip 1201))) (.fork (.fork (.fork
    (.tip 341) (.tip 1750)) (.fork (.tip 1032) (.tip 2460))) (.fork (.fork (.tip 675) (.tip 2104))
    (.tip 1387))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 21) (.tip 1421)) (.fork
    (.tip 705) (.tip 2135))) (.fork (.fork (.tip 370) (.tip 1786)) (.fork (.tip 1062) (.tip 2493))))
    (.fork (.fork (.fork (.tip 197) (.tip 1599)) (.fork (.tip 888) (.tip 2313))) (.fork (.fork (.tip
    546) (.tip 1958)) (.tip 1235)))) (.fork (.fork (.fork (.fork (.tip 111) (.tip 1505)) (.fork
    (.tip 795) (.tip 2221))) (.fork (.fork (.tip 450) (.tip 1873)) (.fork (.tip 1146) (.tip 2576))))
    (.fork (.fork (.fork (.tip 287) (.tip 1692)) (.fork (.tip 978) (.tip 2402))) (.fork (.fork (.tip
    626) (.tip 2044)) (.tip 1330))))) (.fork (.fork (.fork (.fork (.fork (.tip 65) (.tip 1465))
    (.fork (.tip 748) (.tip 2182))) (.fork (.fork (.tip 410) (.tip 1826)) (.fork (.tip 1107) (.tip
    2535)))) (.fork (.fork (.fork (.tip 240) (.tip 1646)) (.fork (.tip 932) (.tip 2357))) (.fork
    (.fork (.tip 588) (.tip 2003)) (.tip 1283)))) (.fork (.fork (.fork (.fork (.tip 156) (.tip
    1552)) (.fork (.tip 842) (.tip 2267))) (.fork (.fork (.tip 498) (.tip 1918)) (.tip 1190)))
    (.fork (.fork (.fork (.tip 332) (.tip 1738)) (.fork (.tip 1023) (.tip 2449))) (.fork (.fork
    (.tip 666) (.tip 2092)) (.tip 1376)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 44)
    (.tip 1445)) (.fork (.tip 727) (.tip 2159))) (.fork (.fork (.tip 389) (.tip 1807)) (.fork (.tip
    1086) (.tip 2513)))) (.fork (.fork (.fork (.tip 218) (.tip 1622)) (.fork (.tip 910) (.tip
    2335))) (.fork (.fork (.tip 566) (.tip 1979)) (.tip 1259)))) (.fork (.fork (.fork (.fork (.tip
    133) (.tip 1528)) (.fork (.tip 819) (.tip 2245))) (.fork (.fork (.tip 474) (.tip 1894)) (.fork
    (.tip 1167) (.tip 2595)))) (.fork (.fork (.fork (.tip 311) (.tip 1714)) (.fork (.tip 1000) (.tip
    2425))) (.fork (.fork (.tip 646) (.tip 2068)) (.tip 1354))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 87) (.tip 1486)) (.fork (.tip 771) (.tip 2201))) (.fork (.fork (.tip 430) (.tip 1849))
    (.fork (.tip 1126) (.tip 2557)))) (.fork (.fork (.fork (.tip 263) (.tip 1670)) (.fork (.tip 954)
    (.tip 2380))) (.fork (.fork (.tip 608) (.tip 2025)) (.tip 1306)))) (.fork (.fork (.fork (.fork
    (.tip 177) (.tip 1576)) (.fork (.tip 865) (.tip 2290))) (.fork (.fork (.tip 522) (.tip 1941))
    (.tip 1212))) (.fork (.fork (.fork (.tip 350) (.tip 1762)) (.fork (.tip 1042) (.tip 2470)))
    (.fork (.fork (.tip 685) (.tip 2116)) (.tip 1398)))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 2) (.tip 1403)) (.fork (.tip 689) (.tip 2121))) (.fork
    (.fork (.tip 354) (.tip 1767)) (.fork (.tip 1046) (.tip 2474)))) (.fork (.fork (.fork (.tip 181)
    (.tip 1581)) (.fork (.tip 869) (.tip 2295))) (.fork (.fork (.tip 527) (.tip 1945)) (.tip
    1217)))) (.fork (.fork (.fork (.fork (.tip 91) (.tip 1489)) (.fork (.tip 775) (.tip 2204)))
    (.fork (.fork (.tip 434) (.tip 1854)) (.fork (.tip 1130) (.tip 2561)))) (.fork (.fork (.fork
    (.tip 268) (.tip 1674)) (.fork (.tip 958) (.tip 2384))) (.fork (.fork (.tip 611) (.tip 2029))
    (.tip 1310))))) (.fork (.fork (.fork (.fork (.fork (.tip 47) (.tip 1450)) (.fork (.tip 732)
    (.tip 2164))) (.fork (.fork (.tip 392) (.tip 1810)) (.fork (.tip 1091) (.tip 2517)))) (.fork
    (.fork (.fork (.tip 222) (.tip 1627)) (.fork (.tip 915) (.tip 2340))) (.fork (.fork (.tip 571)
    (.tip 1984)) (.tip 1264)))) (.fork (.fork (.fork (.fork (.tip 138) (.tip 1533)) (.fork (.tip
    823) (.tip 2249))) (.fork (.fork (.tip 478) (.tip 1899)) (.fork (.tip 1171) (.tip 2599))))
    (.fork (.fork (.fork (.tip 316) (.tip 1719)) (.fork (.tip 1005) (.tip 2429))) (.fork (.fork
    (.tip 650) (.tip 2073)) (.tip 1359)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 26)
    (.tip 1425)) (.fork (.tip 708) (.tip 2139))) (.fork (.fork (.tip 374) (.tip 1791)) (.fork (.tip
    1067) (.tip 2498)))) (.fork (.fork (.fork (.tip 201) (.tip 1604)) (.fork (.tip 893) (.tip
    2318))) (.fork (.fork (.tip 551) (.tip 1961)) (.tip 1240)))) (.fork (.fork (.fork (.fork (.tip
    115) (.tip 1509)) (.fork (.tip 799) (.tip 2226))) (.fork (.fork (.tip 454) (.tip 1877)) (.fork
    (.tip 1150) (.tip 2579)))) (.fork (.fork (.fork (.tip 291) (.tip 1696)) (.fork (.tip 982) (.tip
    2405))) (.fork (.fork (.tip 630) (.tip 2048)) (.tip 1335))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 69) (.tip 1470)) (.fork (.tip 752) (.tip 2185))) (.fork (.fork (.tip 414) (.tip 1830))
    (.fork (.tip 1111) (.tip 2540)))) (.fork (.fork (.fork (.tip 244) (.tip 1650)) (.fork (.tip 936)
    (.tip 2362))) (.fork (.fork (.tip 592) (.tip 2008)) (.tip 1288)))) (.fork (.fork (.fork (.fork
    (.tip 161) (.tip 1556)) (.fork (.tip 846) (.tip 2272))) (.fork (.fork (.tip 503) (.tip 1922))
    (.tip 1195))) (.fork (.fork (.fork (.tip 336) (.tip 1743)) (.fork (.tip 1026) (.tip 2454)))
    (.fork (.fork (.tip 670) (.tip 2097)) (.tip 1380))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 13) (.tip 1414)) (.fork (.tip 699) (.tip 2130))) (.fork (.fork (.tip 364)
    (.tip 1779)) (.fork (.tip 1056) (.tip 2486)))) (.fork (.fork (.fork (.tip 191) (.tip 1593))
    (.fork (.tip 882) (.tip 2306))) (.fork (.fork (.tip 539) (.tip 1953)) (.tip 1228)))) (.fork
    (.fork (.fork (.fork (.tip 104) (.tip 1499)) (.fork (.tip 787) (.tip 2214))) (.fork (.fork (.tip
    443) (.tip 1866)) (.fork (.tip 1140) (.tip 2571)))) (.fork (.fork (.fork (.tip 279) (.tip 1685))
    (.fork (.tip 971) (.tip 2395))) (.fork (.fork (.tip 621) (.tip 2038)) (.tip 1322))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 59) (.tip 1459)) (.fork (.tip 742) (.tip 2176))) (.fork (.fork
    (.tip 404) (.tip 1820)) (.fork (.tip 1101) (.tip 2528)))) (.fork (.fork (.fork (.tip 233) (.tip
    1638)) (.fork (.tip 925) (.tip 2351))) (.fork (.fork (.tip 580) (.tip 1996)) (.tip 1276))))
    (.fork (.fork (.fork (.fork (.tip 149) (.tip 1544)) (.fork (.tip 836) (.tip 2260))) (.fork
    (.fork (.tip 490) (.tip 1911)) (.tip 1183))) (.fork (.fork (.fork (.tip 326) (.tip 1731)) (.fork
    (.tip 1016) (.tip 2442))) (.fork (.fork (.tip 661) (.tip 2085)) (.tip 1369)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 38) (.tip 1437)) (.fork (.tip 720) (.tip 2152))) (.fork (.fork
    (.tip 384) (.tip 1801)) (.fork (.tip 1079) (.tip 2507)))) (.fork (.fork (.fork (.tip 212) (.tip
    1616)) (.fork (.tip 903) (.tip 2329))) (.fork (.fork (.tip 560) (.tip 1971)) (.tip 1251))))
    (.fork (.fork (.fork (.fork (.tip 126) (.tip 1520)) (.fork (.tip 811) (.tip 2238))) (.fork
    (.fork (.tip 466) (.tip 1887)) (.fork (.tip 1160) (.tip 2589)))) (.fork (.fork (.fork (.tip 303)
    (.tip 1707)) (.fork (.tip 994) (.tip 2417))) (.fork (.fork (.tip 640) (.tip 2061)) (.tip
    1346))))) (.fork (.fork (.fork (.fork (.fork (.tip 80) (.tip 1481)) (.fork (.tip 763) (.tip
    2194))) (.fork (.fork (.tip 425) (.tip 1842)) (.fork (.tip 1120) (.tip 2551)))) (.fork (.fork
    (.fork (.tip 255) (.tip 1662)) (.fork (.tip 947) (.tip 2373))) (.fork (.fork (.tip 602) (.tip
    2019)) (.tip 1300)))) (.fork (.fork (.fork (.fork (.tip 171) (.tip 1569)) (.fork (.tip 858)
    (.tip 2284))) (.fork (.fork (.tip 515) (.tip 1934)) (.tip 1206))) (.fork (.fork (.fork (.tip
    345) (.tip 1755)) (.fork (.tip 1036) (.tip 2464))) (.fork (.fork (.tip 679) (.tip 2108)) (.tip
    1392)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 7) (.tip 1408))
    (.fork (.tip 694) (.tip 2126))) (.fork (.fork (.tip 359) (.tip 1773)) (.fork (.tip 1051) (.tip
    2480)))) (.fork (.fork (.fork (.tip 186) (.tip 1586)) (.fork (.tip 876) (.tip 2300))) (.fork
    (.fork (.tip 533) (.tip 1949)) (.tip 1222)))) (.fork (.fork (.fork (.fork (.tip 98) (.tip 1494))
    (.fork (.tip 781) (.tip 2209))) (.fork (.fork (.tip 438) (.tip 1860)) (.fork (.tip 1135) (.tip
    2566)))) (.fork (.fork (.fork (.tip 274) (.tip 1680)) (.fork (.tip 965) (.tip 2390))) (.fork
    (.fork (.tip 616) (.tip 2034)) (.tip 1316))))) (.fork (.fork (.fork (.fork (.fork (.tip 53)
    (.tip 1455)) (.fork (.tip 737) (.tip 2170))) (.fork (.fork (.tip 398) (.tip 1815)) (.fork (.tip
    1096) (.tip 2522)))) (.fork (.fork (.fork (.tip 228) (.tip 1632)) (.fork (.tip 920) (.tip
    2345))) (.fork (.fork (.tip 575) (.tip 1990)) (.tip 1269)))) (.fork (.fork (.fork (.fork (.tip
    143) (.tip 1539)) (.fork (.tip 830) (.tip 2254))) (.fork (.fork (.tip 484) (.tip 1905)) (.tip
    1178))) (.fork (.fork (.fork (.tip 321) (.tip 1725)) (.fork (.tip 1010) (.tip 2435))) (.fork
    (.fork (.tip 656) (.tip 2079)) (.tip 1364)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    32) (.tip 1431)) (.fork (.tip 714) (.tip 2145))) (.fork (.fork (.tip 379) (.tip 1796)) (.fork
    (.tip 1073) (.tip 2502)))) (.fork (.fork (.fork (.tip 207) (.tip 1610)) (.fork (.tip 898) (.tip
    2323))) (.fork (.fork (.tip 556) (.tip 1966)) (.tip 1246)))) (.fork (.fork (.fork (.fork (.tip
    120) (.tip 1514)) (.fork (.tip 805) (.tip 2232))) (.fork (.fork (.tip 460) (.tip 1882)) (.fork
    (.tip 1155) (.tip 2584)))) (.fork (.fork (.fork (.tip 297) (.tip 1702)) (.fork (.tip 988) (.tip
    2411))) (.fork (.fork (.tip 635) (.tip 2054)) (.tip 1341))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 74) (.tip 1476)) (.fork (.tip 757) (.tip 2189))) (.fork (.fork (.tip 420) (.tip 1836))
    (.fork (.tip 1116) (.tip 2546)))) (.fork (.fork (.fork (.tip 249) (.tip 1656)) (.fork (.tip 942)
    (.tip 2367))) (.fork (.fork (.tip 597) (.tip 2013)) (.tip 1294)))) (.fork (.fork (.fork (.fork
    (.tip 167) (.tip 1563)) (.fork (.tip 853) (.tip 2278))) (.fork (.fork (.tip 509) (.tip 1928))
    (.tip 1200))) (.fork (.fork (.fork (.tip 340) (.tip 1749)) (.fork (.tip 1031) (.tip 2459)))
    (.fork (.fork (.tip 674) (.tip 2103)) (.tip 1386))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 20) (.tip 1419)) (.fork (.tip 704) (.tip 2134))) (.fork (.fork (.tip 369)
    (.tip 1785)) (.fork (.tip 1061) (.tip 2492)))) (.fork (.fork (.fork (.tip 196) (.tip 1598))
    (.fork (.tip 887) (.tip 2312))) (.fork (.fork (.tip 545) (.tip 1957)) (.tip 1234)))) (.fork
    (.fork (.fork (.fork (.tip 110) (.tip 1504)) (.fork (.tip 793) (.tip 2220))) (.fork (.fork (.tip
    448) (.tip 1872)) (.fork (.tip 1145) (.tip 2575)))) (.fork (.fork (.fork (.tip 285) (.tip 1691))
    (.fork (.tip 977) (.tip 2401))) (.fork (.fork (.tip 625) (.tip 2043)) (.tip 1328))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 64) (.tip 1464)) (.fork (.tip 747) (.tip 2181))) (.fork (.fork
    (.tip 409) (.tip 1825)) (.fork (.tip 1106) (.tip 2534)))) (.fork (.fork (.fork (.tip 239) (.tip
    1644)) (.fork (.tip 931) (.tip 2356))) (.fork (.fork (.tip 586) (.tip 2002)) (.tip 1282))))
    (.fork (.fork (.fork (.fork (.tip 155) (.tip 1550)) (.fork (.tip 840) (.tip 2266))) (.fork
    (.fork (.tip 497) (.tip 1917)) (.tip 1189))) (.fork (.fork (.fork (.tip 331) (.tip 1737)) (.fork
    (.tip 1022) (.tip 2448))) (.fork (.fork (.tip 665) (.tip 2091)) (.tip 1375)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 43) (.tip 1443)) (.fork (.tip 726) (.tip 2158))) (.fork (.fork
    (.tip 388) (.tip 1806)) (.fork (.tip 1085) (.tip 2512)))) (.fork (.fork (.fork (.tip 217) (.tip
    1621)) (.fork (.tip 909) (.tip 2334))) (.fork (.fork (.tip 565) (.tip 1977)) (.tip 1258))))
    (.fork (.fork (.fork (.fork (.tip 132) (.tip 1526)) (.fork (.tip 817) (.tip 2244))) (.fork
    (.fork (.tip 472) (.tip 1893)) (.fork (.tip 1165) (.tip 2594)))) (.fork (.fork (.fork (.tip 309)
    (.tip 1713)) (.fork (.tip 999) (.tip 2423))) (.fork (.fork (.tip 645) (.tip 2067)) (.tip
    1353))))) (.fork (.fork (.fork (.fork (.fork (.tip 86) (.tip 1485)) (.fork (.tip 769) (.tip
    2200))) (.fork (.fork (.tip 429) (.tip 1848)) (.fork (.tip 1125) (.tip 2556)))) (.fork (.fork
    (.fork (.tip 261) (.tip 1669)) (.fork (.tip 952) (.tip 2379))) (.fork (.fork (.tip 607) (.tip
    2024)) (.tip 1305)))) (.fork (.fork (.fork (.fork (.tip 176) (.tip 1574)) (.fork (.tip 864)
    (.tip 2289))) (.fork (.fork (.tip 521) (.tip 1940)) (.tip 1211))) (.fork (.fork (.fork (.tip
    349) (.tip 1761)) (.fork (.tip 1041) (.tip 2469))) (.fork (.fork (.tip 684) (.tip 2114)) (.tip
    1397))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 5) (.tip
    1406)) (.fork (.tip 692) (.tip 2123))) (.fork (.fork (.tip 357) (.tip 1769)) (.fork (.tip 1048)
    (.tip 2476)))) (.fork (.fork (.fork (.tip 183) (.tip 1583)) (.fork (.tip 872) (.tip 2298)))
    (.fork (.fork (.tip 529) (.tip 1947)) (.tip 1220)))) (.fork (.fork (.fork (.fork (.tip 95) (.tip
    1492)) (.fork (.tip 779) (.tip 2207))) (.fork (.fork (.tip 436) (.tip 1856)) (.fork (.tip 1133)
    (.tip 2563)))) (.fork (.fork (.fork (.tip 270) (.tip 1677)) (.fork (.tip 961) (.tip 2387)))
    (.fork (.fork (.tip 614) (.tip 2031)) (.tip 1314))))) (.fork (.fork (.fork (.fork (.fork (.tip
    50) (.tip 1452)) (.fork (.tip 734) (.tip 2166))) (.fork (.fork (.tip 395) (.tip 1813)) (.fork
    (.tip 1093) (.tip 2519)))) (.fork (.fork (.fork (.tip 225) (.tip 1630)) (.fork (.tip 917) (.tip
    2342))) (.fork (.fork (.tip 573) (.tip 1986)) (.tip 1266)))) (.fork (.fork (.fork (.fork (.tip
    141) (.tip 1535)) (.fork (.tip 827) (.tip 2252))) (.fork (.fork (.tip 482) (.tip 1901)) (.fork
    (.tip 1175) (.tip 2601)))) (.fork (.fork (.fork (.tip 318) (.tip 1721)) (.fork (.tip 1008) (.tip
    2433))) (.fork (.fork (.tip 652) (.tip 2075)) (.tip 1362)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 29) (.tip 1428)) (.fork (.tip 711) (.tip 2143))) (.fork (.fork (.tip 377)
    (.tip 1793)) (.fork (.tip 1069) (.tip 2500)))) (.fork (.fork (.fork (.tip 204) (.tip 1607))
    (.fork (.tip 896) (.tip 2320))) (.fork (.fork (.tip 553) (.tip 1964)) (.tip 1243)))) (.fork
    (.fork (.fork (.fork (.tip 117) (.tip 1512)) (.fork (.tip 803) (.tip 2228))) (.fork (.fork (.tip
    458) (.tip 1879)) (.fork (.tip 1153) (.tip 2581)))) (.fork (.fork (.fork (.tip 295) (.tip 1699))
    (.fork (.tip 985) (.tip 2409))) (.fork (.fork (.tip 632) (.tip 2052)) (.tip 1337))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 71) (.tip 1473)) (.fork (.tip 755) (.tip 2187))) (.fork (.fork
    (.tip 417) (.tip 1834)) (.fork (.tip 1113) (.tip 2542)))) (.fork (.fork (.fork (.tip 246) (.tip
    1654)) (.fork (.tip 939) (.tip 2364))) (.fork (.fork (.tip 595) (.tip 2010)) (.tip 1291))))
    (.fork (.fork (.fork (.fork (.tip 164) (.tip 1559)) (.fork (.tip 849) (.tip 2274))) (.fork
    (.fork (.tip 506) (.tip 1926)) (.tip 1198))) (.fork (.fork (.fork (.tip 338) (.tip 1745)) (.fork
    (.tip 1029) (.tip 2456))) (.fork (.fork (.tip 672) (.tip 2099)) (.tip 1383))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 1416)) (.fork (.tip 702) (.tip 2132))) (.fork
    (.fork (.tip 367) (.tip 1781)) (.fork (.tip 1058) (.tip 2488)))) (.fork (.fork (.fork (.tip 193)
    (.tip 1596)) (.fork (.tip 885) (.tip 2309))) (.fork (.fork (.tip 541) (.tip 1955)) (.tip
    1231)))) (.fork (.fork (.fork (.fork (.tip 107) (.tip 1502)) (.fork (.tip 791) (.tip 2216)))
    (.fork (.fork (.tip 446) (.tip 1868)) (.fork (.tip 1143) (.tip 2573)))) (.fork (.fork (.fork
    (.tip 283) (.tip 1688)) (.fork (.tip 973) (.tip 2398))) (.fork (.fork (.tip 623) (.tip 2040))
    (.tip 1326))))) (.fork (.fork (.fork (.fork (.fork (.tip 61) (.tip 1461)) (.fork (.tip 745)
    (.tip 2178))) (.fork (.fork (.tip 406) (.tip 1823)) (.fork (.tip 1103) (.tip 2530)))) (.fork
    (.fork (.fork (.tip 236) (.tip 1642)) (.fork (.tip 928) (.tip 2353))) (.fork (.fork (.tip 584)
    (.tip 1998)) (.tip 1278)))) (.fork (.fork (.fork (.fork (.tip 152) (.tip 1548)) (.fork (.tip
    838) (.tip 2262))) (.fork (.fork (.tip 494) (.tip 1913)) (.tip 1186))) (.fork (.fork (.fork
    (.tip 329) (.tip 1733)) (.fork (.tip 1019) (.tip 2444))) (.fork (.fork (.tip 663) (.tip 2087))
    (.tip 1372)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 41) (.tip 1441)) (.fork (.tip
    723) (.tip 2154))) (.fork (.fork (.tip 386) (.tip 1803)) (.fork (.tip 1081) (.tip 2509))))
    (.fork (.fork (.fork (.tip 215) (.tip 1618)) (.fork (.tip 906) (.tip 2332))) (.fork (.fork (.tip
    563) (.tip 1975)) (.tip 1254)))) (.fork (.fork (.fork (.fork (.tip 129) (.tip 1524)) (.fork
    (.tip 815) (.tip 2240))) (.fork (.fork (.tip 470) (.tip 1889)) (.fork (.tip 1163) (.tip 2591))))
    (.fork (.fork (.fork (.tip 306) (.tip 1709)) (.fork (.tip 996) (.tip 2421))) (.fork (.fork (.tip
    642) (.tip 2063)) (.tip 1349))))) (.fork (.fork (.fork (.fork (.fork (.tip 83) (.tip 1483))
    (.fork (.tip 767) (.tip 2196))) (.fork (.fork (.tip 427) (.tip 1844)) (.fork (.tip 1123) (.tip
    2553)))) (.fork (.fork (.fork (.tip 259) (.tip 1666)) (.fork (.tip 950) (.tip 2376))) (.fork
    (.fork (.tip 604) (.tip 2022)) (.tip 1303)))) (.fork (.fork (.fork (.fork (.tip 174) (.tip
    1571)) (.fork (.tip 860) (.tip 2287))) (.fork (.fork (.tip 517) (.tip 1938)) (.tip 1209)))
    (.fork (.fork (.fork (.tip 347) (.tip 1757)) (.fork (.tip 1039) (.tip 2466))) (.fork (.fork
    (.tip 682) (.tip 2112)) (.tip 1395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 10) (.tip 1411)) (.fork (.tip 697) (.tip 2128))) (.fork (.fork (.tip 362) (.tip
    1775)) (.fork (.tip 1053) (.tip 2482)))) (.fork (.fork (.fork (.tip 188) (.tip 1590)) (.fork
    (.tip 878) (.tip 2303))) (.fork (.fork (.tip 535) (.tip 1951)) (.tip 1225)))) (.fork (.fork
    (.fork (.fork (.tip 101) (.tip 1497)) (.fork (.tip 785) (.tip 2211))) (.fork (.fork (.tip 441)
    (.tip 1862)) (.fork (.tip 1138) (.tip 2568)))) (.fork (.fork (.fork (.tip 276) (.tip 1683))
    (.fork (.tip 967) (.tip 2392))) (.fork (.fork (.tip 618) (.tip 2036)) (.tip 1319))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 56) (.tip 1457)) (.fork (.tip 739) (.tip 2172))) (.fork (.fork
    (.tip 401) (.tip 1818)) (.fork (.tip 1098) (.tip 2524)))) (.fork (.fork (.fork (.tip 231) (.tip
    1636)) (.fork (.tip 923) (.tip 2348))) (.fork (.fork (.tip 578) (.tip 1992)) (.tip 1272))))
    (.fork (.fork (.fork (.fork (.tip 146) (.tip 1541)) (.fork (.tip 833) (.tip 2256))) (.fork
    (.fork (.tip 488) (.tip 1907)) (.tip 1181))) (.fork (.fork (.fork (.tip 324) (.tip 1727)) (.fork
    (.tip 1013) (.tip 2438))) (.fork (.fork (.tip 658) (.tip 2081)) (.tip 1367)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 35) (.tip 1434)) (.fork (.tip 717) (.tip 2148))) (.fork (.fork
    (.tip 381) (.tip 1798)) (.fork (.tip 1075) (.tip 2504)))) (.fork (.fork (.fork (.tip 209) (.tip
    1613)) (.fork (.tip 901) (.tip 2326))) (.fork (.fork (.tip 558) (.tip 1969)) (.tip 1249))))
    (.fork (.fork (.fork (.fork (.tip 123) (.tip 1518)) (.fork (.tip 809) (.tip 2234))) (.fork
    (.fork (.tip 464) (.tip 1884)) (.fork (.tip 1158) (.tip 2586)))) (.fork (.fork (.fork (.tip 301)
    (.tip 1705)) (.fork (.tip 991) (.tip 2415))) (.fork (.fork (.tip 637) (.tip 2057)) (.tip
    1343))))) (.fork (.fork (.fork (.fork (.fork (.tip 77) (.tip 1479)) (.fork (.tip 761) (.tip
    2191))) (.fork (.fork (.tip 423) (.tip 1839)) (.fork (.tip 1118) (.tip 2548)))) (.fork (.fork
    (.fork (.tip 252) (.tip 1660)) (.fork (.tip 944) (.tip 2370))) (.fork (.fork (.tip 600) (.tip
    2017)) (.tip 1297)))) (.fork (.fork (.fork (.fork (.tip 169) (.tip 1565)) (.fork (.tip 856)
    (.tip 2281))) (.fork (.fork (.tip 512) (.tip 1932)) (.tip 1203))) (.fork (.fork (.fork (.tip
    343) (.tip 1751)) (.fork (.tip 1034) (.tip 2461))) (.fork (.fork (.tip 677) (.tip 2105)) (.tip
    1389))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 22) (.tip 1423)) (.fork (.tip
    706) (.tip 2137))) (.fork (.fork (.tip 372) (.tip 1787)) (.fork (.tip 1063) (.tip 2494))))
    (.fork (.fork (.fork (.tip 198) (.tip 1601)) (.fork (.tip 890) (.tip 2315))) (.fork (.fork (.tip
    547) (.tip 1959)) (.tip 1237)))) (.fork (.fork (.fork (.fork (.tip 112) (.tip 1507)) (.fork
    (.tip 797) (.tip 2222))) (.fork (.fork (.tip 452) (.tip 1874)) (.fork (.tip 1148) (.tip 2577))))
    (.fork (.fork (.fork (.tip 289) (.tip 1694)) (.fork (.tip 980) (.tip 2403))) (.fork (.fork (.tip
    627) (.tip 2045)) (.tip 1331))))) (.fork (.fork (.fork (.fork (.fork (.tip 67) (.tip 1467))
    (.fork (.tip 750) (.tip 2183))) (.fork (.fork (.tip 412) (.tip 1828)) (.fork (.tip 1108) (.tip
    2536)))) (.fork (.fork (.fork (.tip 241) (.tip 1648)) (.fork (.tip 933) (.tip 2359))) (.fork
    (.fork (.tip 590) (.tip 2004)) (.tip 1285)))) (.fork (.fork (.fork (.fork (.tip 158) (.tip
    1553)) (.fork (.tip 844) (.tip 2268))) (.fork (.fork (.tip 500) (.tip 1919)) (.tip 1192)))
    (.fork (.fork (.fork (.tip 333) (.tip 1739)) (.fork (.tip 1024) (.tip 2450))) (.fork (.fork
    (.tip 667) (.tip 2093)) (.tip 1378)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 45)
    (.tip 1446)) (.fork (.tip 729) (.tip 2160))) (.fork (.fork (.tip 390) (.tip 1808)) (.fork (.tip
    1087) (.tip 2514)))) (.fork (.fork (.fork (.tip 220) (.tip 1624)) (.fork (.tip 912) (.tip
    2337))) (.fork (.fork (.tip 568) (.tip 1980)) (.tip 1260)))) (.fork (.fork (.fork (.fork (.tip
    135) (.tip 1529)) (.fork (.tip 821) (.tip 2246))) (.fork (.fork (.tip 476) (.tip 1895)) (.fork
    (.tip 1169) (.tip 2596)))) (.fork (.fork (.fork (.tip 312) (.tip 1715)) (.fork (.tip 1002) (.tip
    2427))) (.fork (.fork (.tip 647) (.tip 2069)) (.tip 1356))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 88) (.tip 1487)) (.fork (.tip 773) (.tip 2202))) (.fork (.fork (.tip 431) (.tip 1850))
    (.fork (.tip 1128) (.tip 2558)))) (.fork (.fork (.fork (.tip 264) (.tip 1672)) (.fork (.tip 955)
    (.tip 2381))) (.fork (.fork (.tip 609) (.tip 2027)) (.tip 1308)))) (.fork (.fork (.fork (.fork
    (.tip 178) (.tip 1577)) (.fork (.tip 866) (.tip 2292))) (.fork (.fork (.tip 523) (.tip 1943))
    (.tip 1214))) (.fork (.fork (.fork (.tip 352) (.tip 1763)) (.fork (.tip 1043) (.tip 2471)))
    (.fork (.fork (.tip 687) (.tip 2117)) (.tip 1400))))))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 0) (.tip 23824)) (.tip 12016)) (.fork (.fork (.tip 6000) (.tip
    29697)) (.tip 17969))) (.fork (.fork (.fork (.tip 2961) (.tip 26752)) (.tip 15040)) (.fork (.tip
    9152) (.tip 20768)))) (.fork (.fork (.fork (.fork (.tip 1441) (.tip 25232)) (.tip 13601)) (.fork
    (.tip 7568) (.tip 19360))) (.fork (.fork (.fork (.tip 4496) (.tip 28193)) (.tip 16464)) (.fork
    (.tip 10544) (.tip 22257))))) (.fork (.fork (.fork (.fork (.fork (.tip 720) (.tip 24496)) (.tip
    12785)) (.fork (.tip 6752) (.tip 18657))) (.fork (.fork (.fork (.tip 3648) (.tip 27488)) (.tip
    15729)) (.fork (.tip 9825) (.tip 21552)))) (.fork (.fork (.fork (.fork (.tip 2208) (.tip 26032))
    (.tip 14337)) (.fork (.tip 8400) (.tip 20081))) (.fork (.fork (.fork (.tip 5328) (.tip 28928))
    (.tip 17185)) (.fork (.tip 11296) (.tip 23056)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 336) (.tip 24160)) (.tip 12432)) (.fork (.fork (.tip 6337) (.tip 30144)) (.tip 18305)))
    (.fork (.fork (.fork (.tip 3297) (.tip 27105)) (.tip 15392)) (.fork (.tip 9489) (.tip 21184))))
    (.fork (.fork (.fork (.fork (.tip 1793) (.tip 25664)) (.tip 13984)) (.fork (.tip 7984) (.tip
    19728))) (.fork (.fork (.fork (.tip 4897) (.tip 28560)) (.tip 16801)) (.fork (.tip 10928) (.tip
    22656))))) (.fork (.fork (.fork (.fork (.fork (.tip 1088) (.tip 24896)) (.tip 13200)) (.fork
    (.tip 7136) (.tip 19024))) (.fork (.fork (.fork (.tip 4080) (.tip 27841)) (.tip 16096)) (.fork
    (.tip 10192) (.tip 21920)))) (.fork (.fork (.fork (.fork (.tip 2593) (.tip 26384)) (.tip 14689))
    (.fork (.tip 8769) (.tip 20417))) (.fork (.fork (.fork (.tip 5664) (.tip 29328)) (.tip 17616))
    (.fork (.tip 11648) (.tip 23393))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    176) (.tip 23985)) (.tip 12224)) (.fork (.fork (.tip 6176) (.tip 29920)) (.tip 18144))) (.fork
    (.fork (.fork (.tip 3136) (.tip 26928)) (.tip 15201)) (.fork (.tip 9313) (.tip 20976)))) (.fork
    (.fork (.fork (.fork (.tip 1632) (.tip 25472)) (.tip 13793)) (.fork (.tip 7760) (.tip 19536)))
    (.fork (.fork (.fork (.tip 4705) (.tip 28368)) (.tip 16640)) (.fork (.tip 10736) (.tip
    22432))))) (.fork (.fork (.fork (.fork (.fork (.tip 912) (.tip 24688)) (.tip 12992)) (.fork
    (.tip 6928) (.tip 18832))) (.fork (.fork (.fork (.tip 3856) (.tip 27664)) (.tip 15904)) (.fork
    (.tip 10016) (.tip 21712)))) (.fork (.fork (.fork (.fork (.tip 2400) (.tip 26224)) (.tip 14528))
    (.fork (.tip 8592) (.tip 20256))) (.fork (.fork (.fork (.tip 5488) (.tip 29136)) (.tip 17408))
    (.fork (.tip 11457) (.tip 23232)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 544) (.tip
    24321)) (.tip 12609)) (.fork (.tip 6544) (.tip 18481))) (.fork (.fork (.fork (.tip 3473) (.tip
    27296)) (.tip 15568)) (.fork (.tip 9664) (.tip 21376)))) (.fork (.fork (.fork (.fork (.tip 2000)
    (.tip 25856)) (.tip 14160)) (.fork (.tip 8192) (.tip 19905))) (.fork (.fork (.fork (.tip 5120)
    (.tip 28752)) (.tip 16992)) (.fork (.tip 11120) (.tip 22881))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 1264) (.tip 25072)) (.tip 13408)) (.fork (.tip 7360) (.tip 19184))) (.fork (.fork
    (.fork (.tip 4288) (.tip 28032)) (.tip 16272)) (.fork (.tip 10368) (.tip 22081)))) (.fork (.fork
    (.fork (.fork (.tip 2784) (.tip 26560)) (.tip 14864)) (.fork (.tip 8976) (.tip 20593))) (.fork
    (.fork (.fork (.tip 5825) (.tip 29504)) (.tip 17808)) (.fork (.tip 11824) (.tip 23616))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 81) (.tip 23904)) (.tip 12128))
    (.fork (.fork (.tip 6081) (.tip 29808)) (.tip 18064))) (.fork (.fork (.fork (.tip 3056) (.tip
    26832)) (.tip 15120)) (.fork (.tip 9233) (.tip 20865)))) (.fork (.fork (.fork (.fork (.tip 1536)
    (.tip 25344)) (.tip 13712)) (.fork (.tip 7680) (.tip 19440))) (.fork (.fork (.fork (.tip 4624)
    (.tip 28288)) (.tip 16560)) (.fork (.tip 10656) (.tip 22352))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 832) (.tip 24577)) (.tip 12880)) (.fork (.tip 6832) (.tip 18752))) (.fork (.fork
    (.fork (.tip 3745) (.tip 27568)) (.tip 15809)) (.fork (.tip 9936) (.tip 21632)))) (.fork (.fork
    (.fork (.fork (.tip 2305) (.tip 26112)) (.tip 14433)) (.fork (.tip 8512) (.tip 20161))) (.fork
    (.fork (.fork (.tip 5408) (.tip 29040)) (.tip 17280)) (.fork (.tip 11377) (.tip 23152))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 417) (.tip 24241)) (.tip 12529)) (.fork (.fork
    (.tip 6432) (.tip 30240)) (.tip 18400))) (.fork (.fork (.fork (.tip 3392) (.tip 27201)) (.tip
    15473)) (.fork (.tip 9569) (.tip 21280)))) (.fork (.fork (.fork (.fork (.tip 1888) (.tip 25776))
    (.tip 14064)) (.fork (.tip 8096) (.tip 19809))) (.fork (.fork (.fork (.tip 4992) (.tip 28672))
    (.tip 16896)) (.fork (.tip 11024) (.tip 22784))))) (.fork (.fork (.fork (.fork (.fork (.tip
    1168) (.tip 24976)) (.tip 13296)) (.fork (.tip 7248) (.tip 19104))) (.fork (.fork (.fork (.tip
    4192) (.tip 27937)) (.tip 16192)) (.fork (.tip 10288) (.tip 22001)))) (.fork (.fork (.fork
    (.fork (.tip 2688) (.tip 26465)) (.tip 14784)) (.fork (.tip 8865) (.tip 20512))) (.fork (.fork
    (.fork (.tip 5744) (.tip 29424)) (.tip 17712)) (.fork (.tip 11744) (.tip 23504))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 256) (.tip 24065)) (.tip 12336)) (.fork (.fork
    (.tip 6257) (.tip 30032)) (.tip 18225))) (.fork (.fork (.fork (.tip 3217) (.tip 27009)) (.tip
    15296)) (.fork (.tip 9408) (.tip 21088)))) (.fork (.fork (.fork (.fork (.tip 1712) (.tip 25552))
    (.tip 13888)) (.fork (.tip 7872) (.tip 19632))) (.fork (.fork (.fork (.tip 4801) (.tip 28464))
    (.tip 16721)) (.fork (.tip 10832) (.tip 22528))))) (.fork (.fork (.fork (.fork (.fork (.tip
    1008) (.tip 24801)) (.tip 13088)) (.fork (.tip 7024) (.tip 18928))) (.fork (.fork (.fork (.tip
    3968) (.tip 27760)) (.tip 16000)) (.fork (.tip 10096) (.tip 21824)))) (.fork (.fork (.fork
    (.fork (.tip 2496) (.tip 26304)) (.tip 14608)) (.fork (.tip 8673) (.tip 20337))) (.fork (.fork
    (.fork (.tip 5584) (.tip 29248)) (.tip 17505)) (.fork (.tip 11553) (.tip 23312)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 624) (.tip 24416)) (.tip 12704)) (.fork (.tip 6640)
    (.tip 18561))) (.fork (.fork (.fork (.tip 3568) (.tip 27392)) (.tip 15648)) (.fork (.tip 9745)
    (.tip 21456)))) (.fork (.fork (.fork (.fork (.tip 2112) (.tip 25936)) (.tip 14241)) (.fork (.tip
    8289) (.tip 20000))) (.fork (.fork (.fork (.tip 5217) (.tip 28848)) (.tip 17104)) (.fork (.tip
    11216) (.tip 22976))))) (.fork (.fork (.fork (.fork (.fork (.tip 1360) (.tip 25152)) (.tip
    13504)) (.fork (.tip 7472) (.tip 19280))) (.fork (.fork (.fork (.tip 4385) (.tip 28113)) (.tip
    16368)) (.fork (.tip 10464) (.tip 22176)))) (.fork (.fork (.fork (.fork (.tip 2880) (.tip
    26656)) (.tip 14960)) (.fork (.tip 9057) (.tip 20673))) (.fork (.fork (.fork (.tip 5920) (.tip
    29600)) (.tip 17888)) (.fork (.tip 11920) (.tip 23728))))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 23856)) (.tip 12065)) (.fork (.fork (.tip
    6048) (.tip 29760)) (.tip 18016))) (.fork (.fork (.fork (.tip 3008) (.tip 26785)) (.tip 15073))
    (.fork (.tip 9185) (.tip 20816)))) (.fork (.fork (.fork (.fork (.tip 1488) (.tip 25281)) (.tip
    13664)) (.fork (.tip 7617) (.tip 19393))) (.fork (.fork (.fork (.tip 4560) (.tip 28241)) (.tip
    16512)) (.fork (.tip 10593) (.tip 22304))))) (.fork (.fork (.fork (.fork (.fork (.tip 768) (.tip
    24544)) (.tip 12832)) (.fork (.tip 6800) (.tip 18704))) (.fork (.fork (.fork (.tip 3696) (.tip
    27521)) (.tip 15776)) (.fork (.tip 9872) (.tip 21584)))) (.fork (.fork (.fork (.fork (.tip 2256)
    (.tip 26064)) (.tip 14384)) (.fork (.tip 8464) (.tip 20128))) (.fork (.fork (.fork (.tip 5360)
    (.tip 28976)) (.tip 17232)) (.fork (.tip 11329) (.tip 23104)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 384) (.tip 24193)) (.tip 12481)) (.fork (.fork (.tip 6385) (.tip 30192))
    (.tip 18353))) (.fork (.fork (.fork (.tip 3345) (.tip 27152)) (.tip 15440)) (.fork (.tip 9536)
    (.tip 21232)))) (.fork (.fork (.fork (.fork (.tip 1840) (.tip 25728)) (.tip 14017)) (.fork (.tip
    8033) (.tip 19776))) (.fork (.fork (.fork (.tip 4944) (.tip 28609)) (.tip 16849)) (.fork (.tip
    10976) (.tip 22720))))) (.fork (.fork (.fork (.fork (.fork (.tip 1121) (.tip 24944)) (.tip
    13248)) (.fork (.tip 7200) (.tip 19056))) (.fork (.fork (.fork (.tip 4129) (.tip 27904)) (.tip
    16144)) (.fork (.tip 10240) (.tip 21953)))) (.fork (.fork (.fork (.fork (.tip 2640) (.tip
    26432)) (.tip 14737)) (.fork (.tip 8832) (.tip 20465))) (.fork (.fork (.fork (.tip 5712) (.tip
    29376)) (.tip 17664)) (.fork (.tip 11696) (.tip 23456))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 208) (.tip 24032)) (.tip 12288)) (.fork (.fork (.tip 6209) (.tip 29984))
    (.tip 18192))) (.fork (.fork (.fork (.tip 3184) (.tip 26976)) (.tip 15248)) (.fork (.tip 9361)
    (.tip 21025)))) (.fork (.fork (.fork (.fork (.tip 1665) (.tip 25520)) (.tip 13841)) (.fork (.tip
    7809) (.tip 19584))) (.fork (.fork (.fork (.tip 4752) (.tip 28416)) (.tip 16688)) (.fork (.tip
    10784) (.tip 22480))))) (.fork (.fork (.fork (.fork (.fork (.tip 960) (.tip 24752)) (.tip
    13040)) (.fork (.tip 6976) (.tip 18881))) (.fork (.fork (.fork (.tip 3920) (.tip 27712)) (.tip
    15952)) (.fork (.tip 10049) (.tip 21760)))) (.fork (.fork (.fork (.fork (.tip 2448) (.tip
    26256)) (.tip 14561)) (.fork (.tip 8640) (.tip 20289))) (.fork (.fork (.fork (.tip 5536) (.tip
    29185)) (.tip 17456)) (.fork (.tip 11504) (.tip 23280)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 577) (.tip 24369)) (.tip 12657)) (.fork (.tip 6592) (.tip 18528))) (.fork (.fork
    (.fork (.tip 3520) (.tip 27344)) (.tip 15601)) (.fork (.tip 9697) (.tip 21424)))) (.fork (.fork
    (.fork (.fork (.tip 2049) (.tip 25904)) (.tip 14208)) (.fork (.tip 8240) (.tip 19953))) (.fork
    (.fork (.fork (.tip 5168) (.tip 28800)) (.tip 17056)) (.fork (.tip 11168) (.tip 22929)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 1312) (.tip 25104)) (.tip 13456)) (.fork (.tip 7424)
    (.tip 19232))) (.fork (.fork (.fork (.tip 4336) (.tip 28065)) (.tip 16320)) (.fork (.tip 10401)
    (.tip 22129)))) (.fork (.fork (.fork (.fork (.tip 2832) (.tip 26608)) (.tip 14912)) (.fork (.tip
    9024) (.tip 20640))) (.fork (.fork (.fork (.tip 5872) (.tip 29552)) (.tip 17840)) (.fork (.tip
    11873) (.tip 23664)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 128)
    (.tip 23937)) (.tip 12176)) (.fork (.fork (.tip 6129) (.tip 29856)) (.tip 18096))) (.fork (.fork
    (.fork (.tip 3088) (.tip 26880)) (.tip 15168)) (.fork (.tip 9280) (.tip 20928)))) (.fork (.fork
    (.fork (.fork (.tip 1569) (.tip 25408)) (.tip 13760)) (.fork (.tip 7728) (.tip 19489))) (.fork
    (.fork (.fork (.tip 4672) (.tip 28336)) (.tip 16593)) (.fork (.tip 10689) (.tip 22384)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 865) (.tip 24625)) (.tip 12929)) (.fork (.tip 6880)
    (.tip 18785))) (.fork (.fork (.fork (.tip 3808) (.tip 27616)) (.tip 15856)) (.fork (.tip 9968)
    (.tip 21680)))) (.fork (.fork (.fork (.fork (.tip 2352) (.tip 26160)) (.tip 14480)) (.fork (.tip
    8545) (.tip 20209))) (.fork (.fork (.fork (.tip 5456) (.tip 29088)) (.tip 17344)) (.fork (.tip
    11424) (.tip 23184)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 480) (.tip 24288))
    (.tip 12576)) (.fork (.tip 6480) (.tip 18433))) (.fork (.fork (.fork (.tip 3425) (.tip 27248))
    (.tip 15520)) (.fork (.tip 9617) (.tip 21328)))) (.fork (.fork (.fork (.fork (.tip 1952) (.tip
    25808)) (.tip 14112)) (.fork (.tip 8144) (.tip 19872))) (.fork (.fork (.fork (.tip 5056) (.tip
    28720)) (.tip 16944)) (.fork (.tip 11072) (.tip 22832))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 1216) (.tip 25024)) (.tip 13345)) (.fork (.tip 7297) (.tip 19152))) (.fork (.fork (.fork
    (.tip 4240) (.tip 27985)) (.tip 16225)) (.fork (.tip 10320) (.tip 22048)))) (.fork (.fork (.fork
    (.fork (.tip 2736) (.tip 26512)) (.tip 14832)) (.fork (.tip 8928) (.tip 20545))) (.fork (.fork
    (.fork (.tip 5792) (.tip 29456)) (.tip 17760)) (.fork (.tip 11777) (.tip 23552))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 289) (.tip 24113)) (.tip 12384)) (.fork (.fork
    (.tip 6304) (.tip 30081)) (.tip 18272))) (.fork (.fork (.fork (.tip 3264) (.tip 27056)) (.tip
    15344)) (.fork (.tip 9441) (.tip 21136)))) (.fork (.fork (.fork (.fork (.tip 1760) (.tip 25616))
    (.tip 13921)) (.fork (.tip 7936) (.tip 19680))) (.fork (.fork (.fork (.tip 4848) (.tip 28512))
    (.tip 16768)) (.fork (.tip 10880) (.tip 22592))))) (.fork (.fork (.fork (.fork (.fork (.tip
    1041) (.tip 24849)) (.tip 13136)) (.fork (.tip 7088) (.tip 18976))) (.fork (.fork (.fork (.tip
    4032) (.tip 27808)) (.tip 16048)) (.fork (.tip 10160) (.tip 21872)))) (.fork (.fork (.fork
    (.fork (.tip 2544) (.tip 26352)) (.tip 14656)) (.fork (.tip 8720) (.tip 20384))) (.fork (.fork
    (.fork (.tip 5616) (.tip 29296)) (.tip 17568)) (.fork (.tip 11600) (.tip 23360)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 672) (.tip 24464)) (.tip 12737)) (.fork (.tip 6688)
    (.tip 18608))) (.fork (.fork (.fork (.tip 3600) (.tip 27440)) (.tip 15681)) (.fork (.tip 9792)
    (.tip 21504)))) (.fork (.fork (.fork (.fork (.tip 2160) (.tip 25984)) (.tip 14304)) (.fork (.tip
    8352) (.tip 20033))) (.fork (.fork (.fork (.tip 5280) (.tip 28880)) (.tip 17152)) (.fork (.tip
    11249) (.tip 23024))))) (.fork (.fork (.fork (.fork (.fork (.tip 1408) (.tip 25200)) (.tip
    13552)) (.fork (.tip 7520) (.tip 19312))) (.fork (.fork (.fork (.tip 4448) (.tip 28160)) (.tip
    16416)) (.fork (.tip 10497) (.tip 22209)))) (.fork (.fork (.fork (.fork (.tip 2928) (.tip
    26704)) (.tip 14992)) (.fork (.tip 9105) (.tip 20721))) (.fork (.fork (.fork (.tip 5953) (.tip
    29648)) (.tip 17921)) (.fork (.tip 11968) (.tip 23776)))))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 23840)) (.tip 12048)) (.fork (.fork
    (.tip 6017) (.tip 29728)) (.tip 17985))) (.fork (.fork (.fork (.tip 2977) (.tip 26768)) (.tip
    15056)) (.fork (.tip 9169) (.tip 20800)))) (.fork (.fork (.fork (.fork (.tip 1472) (.tip 25264))
    (.tip 13632)) (.fork (.tip 7600) (.tip 19376))) (.fork (.fork (.fork (.tip 4528) (.tip 28224))
    (.tip 16481)) (.fork (.tip 10576) (.tip 22288))))) (.fork (.fork (.fork (.fork (.fork (.tip 737)
    (.tip 24528)) (.tip 12801)) (.fork (.tip 6768) (.tip 18688))) (.fork (.fork (.fork (.tip 3680)
    (.tip 27504)) (.tip 15760)) (.fork (.tip 9856) (.tip 21568)))) (.fork (.fork (.fork (.fork (.tip
    2240) (.tip 26048)) (.tip 14368)) (.fork (.tip 8432) (.tip 20097))) (.fork (.fork (.fork (.tip
    5344) (.tip 28944)) (.tip 17216)) (.fork (.tip 11313) (.tip 23088)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 353) (.tip 24177)) (.tip 12464)) (.fork (.fork (.tip 6368) (.tip
    30160)) (.tip 18336))) (.fork (.fork (.fork (.tip 3328) (.tip 27136)) (.tip 15408)) (.fork (.tip
    9505) (.tip 21216)))) (.fork (.fork (.fork (.fork (.tip 1824) (.tip 25696)) (.tip 14000)) (.fork
    (.tip 8016) (.tip 19745))) (.fork (.fork (.fork (.tip 4928) (.tip 28592)) (.tip 16832)) (.fork
    (.tip 10945) (.tip 22688))))) (.fork (.fork (.fork (.fork (.fork (.tip 1104) (.tip 24913)) (.tip
    13217)) (.fork (.tip 7168) (.tip 19040))) (.fork (.fork (.fork (.tip 4112) (.tip 27872)) (.tip
    16112)) (.fork (.tip 10224) (.tip 21937)))) (.fork (.fork (.fork (.fork (.tip 2624) (.tip
    26416)) (.tip 14720)) (.fork (.tip 8800) (.tip 20448))) (.fork (.fork (.fork (.tip 5680) (.tip
    29360)) (.tip 17633)) (.fork (.tip 11664) (.tip 23424))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 192) (.tip 24001)) (.tip 12256)) (.fork (.fork (.tip 6193) (.tip 29952))
    (.tip 18161))) (.fork (.fork (.fork (.tip 3152) (.tip 26945)) (.tip 15232)) (.fork (.tip 9344)
    (.tip 21008)))) (.fork (.fork (.fork (.fork (.tip 1648) (.tip 25488)) (.tip 13824)) (.fork (.tip
    7792) (.tip 19553))) (.fork (.fork (.fork (.tip 4736) (.tip 28400)) (.tip 16657)) (.fork (.tip
    10753) (.tip 22448))))) (.fork (.fork (.fork (.fork (.fork (.tip 929) (.tip 24720)) (.tip
    13008)) (.fork (.tip 6945) (.tip 18864))) (.fork (.fork (.fork (.tip 3888) (.tip 27681)) (.tip
    15920)) (.fork (.tip 10033) (.tip 21744)))) (.fork (.fork (.fork (.fork (.tip 2432) (.tip
    26240)) (.tip 14544)) (.fork (.tip 8609) (.tip 20273))) (.fork (.fork (.fork (.tip 5520) (.tip
    29168)) (.tip 17440)) (.fork (.tip 11488) (.tip 23248)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 560) (.tip 24352)) (.tip 12640)) (.fork (.tip 6561) (.tip 18512))) (.fork (.fork
    (.fork (.tip 3504) (.tip 27328)) (.tip 15584)) (.fork (.tip 9681) (.tip 21392)))) (.fork (.fork
    (.fork (.fork (.tip 2032) (.tip 25872)) (.tip 14177)) (.fork (.tip 8224) (.tip 19936))) (.fork
    (.fork (.fork (.tip 5136) (.tip 28784)) (.tip 17024)) (.fork (.tip 11137) (.tip 22912)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 1281) (.tip 25088)) (.tip 13424)) (.fork (.tip 7392)
    (.tip 19216))) (.fork (.fork (.fork (.tip 4320) (.tip 28049)) (.tip 16289)) (.fork (.tip 10384)
    (.tip 22112)))) (.fork (.fork (.fork (.fork (.tip 2816) (.tip 26592)) (.tip 14896)) (.fork (.tip
    8993) (.tip 20609))) (.fork (.fork (.fork (.tip 5856) (.tip 29520)) (.tip 17824)) (.fork (.tip
    11856) (.tip 23632)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 112)
    (.tip 23921)) (.tip 12144)) (.fork (.fork (.tip 6112) (.tip 29825)) (.tip 18080))) (.fork (.fork
    (.fork (.tip 3072) (.tip 26849)) (.tip 15137)) (.fork (.tip 9249) (.tip 20896)))) (.fork (.fork
    (.fork (.fork (.tip 1552) (.tip 25376)) (.tip 13729)) (.fork (.tip 7696) (.tip 19472))) (.fork
    (.fork (.fork (.tip 4641) (.tip 28304)) (.tip 16576)) (.fork (.tip 10672) (.tip 22368)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 848) (.tip 24608)) (.tip 12912)) (.fork (.tip 6864)
    (.tip 18768))) (.fork (.fork (.fork (.tip 3776) (.tip 27585)) (.tip 15840)) (.fork (.tip 9952)
    (.tip 21648)))) (.fork (.fork (.fork (.fork (.tip 2336) (.tip 26144)) (.tip 14464)) (.fork (.tip
    8528) (.tip 20192))) (.fork (.fork (.fork (.tip 5424) (.tip 29057)) (.tip 17312)) (.fork (.tip
    11393) (.tip 23168)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 448) (.tip 24257))
    (.tip 12545)) (.fork (.tip 6464) (.tip 18417))) (.fork (.fork (.fork (.tip 3409) (.tip 27232))
    (.tip 15504)) (.fork (.tip 9600) (.tip 21296)))) (.fork (.fork (.fork (.fork (.tip 1920) (.tip
    25792)) (.tip 14081)) (.fork (.tip 8112) (.tip 19840))) (.fork (.fork (.fork (.tip 5024) (.tip
    28688)) (.tip 16912)) (.fork (.tip 11041) (.tip 22816))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 1185) (.tip 25008)) (.tip 13328)) (.fork (.tip 7280) (.tip 19120))) (.fork (.fork (.fork
    (.tip 4208) (.tip 27968)) (.tip 16208)) (.fork (.tip 10304) (.tip 22017)))) (.fork (.fork (.fork
    (.fork (.tip 2720) (.tip 26496)) (.tip 14800)) (.fork (.tip 8896) (.tip 20529))) (.fork (.fork
    (.fork (.tip 5776) (.tip 29440)) (.tip 17744)) (.fork (.tip 11760) (.tip 23521))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 272) (.tip 24096)) (.tip 12353)) (.fork (.fork
    (.tip 6273) (.tip 30064)) (.tip 18241))) (.fork (.fork (.fork (.tip 3233) (.tip 27040)) (.tip
    15328)) (.fork (.tip 9425) (.tip 21104)))) (.fork (.fork (.fork (.fork (.tip 1729) (.tip 25584))
    (.tip 13904)) (.fork (.tip 7904) (.tip 19649))) (.fork (.fork (.fork (.tip 4832) (.tip 28481))
    (.tip 16752)) (.fork (.tip 10849) (.tip 22560))))) (.fork (.fork (.fork (.fork (.fork (.tip
    1024) (.tip 24832)) (.tip 13120)) (.fork (.tip 7056) (.tip 18945))) (.fork (.fork (.fork (.tip
    4000) (.tip 27777)) (.tip 16032)) (.fork (.tip 10128) (.tip 21840)))) (.fork (.fork (.fork
    (.fork (.tip 2528) (.tip 26320)) (.tip 14625)) (.fork (.tip 8704) (.tip 20353))) (.fork (.fork
    (.fork (.tip 5600) (.tip 29264)) (.tip 17536)) (.fork (.tip 11584) (.tip 23344)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 641) (.tip 24433)) (.tip 12721)) (.fork (.tip 6657)
    (.tip 18592))) (.fork (.fork (.fork (.tip 3584) (.tip 27408)) (.tip 15665)) (.fork (.tip 9761)
    (.tip 21488)))) (.fork (.fork (.fork (.fork (.tip 2128) (.tip 25968)) (.tip 14272)) (.fork (.tip
    8320) (.tip 20017))) (.fork (.fork (.fork (.tip 5248) (.tip 28864)) (.tip 17121)) (.fork (.tip
    11232) (.tip 22993))))) (.fork (.fork (.fork (.fork (.fork (.tip 1377) (.tip 25168)) (.tip
    13536)) (.fork (.tip 7489) (.tip 19296))) (.fork (.fork (.fork (.tip 4416) (.tip 28129)) (.tip
    16385)) (.fork (.tip 10480) (.tip 22193)))) (.fork (.fork (.fork (.fork (.tip 2897) (.tip
    26672)) (.tip 14976)) (.fork (.tip 9088) (.tip 20704))) (.fork (.fork (.fork (.tip 5936) (.tip
    29632)) (.tip 17905)) (.fork (.tip 11937) (.tip 23745))))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 64) (.tip 23888)) (.tip 12096)) (.fork (.fork (.tip
    6065) (.tip 29776)) (.tip 18033))) (.fork (.fork (.fork (.tip 3025) (.tip 26816)) (.tip 15104))
    (.fork (.tip 9216) (.tip 20848)))) (.fork (.fork (.fork (.fork (.tip 1505) (.tip 25312)) (.tip
    13680)) (.fork (.tip 7648) (.tip 19424))) (.fork (.fork (.fork (.tip 4592) (.tip 28272)) (.tip
    16528)) (.fork (.tip 10624) (.tip 22320))))) (.fork (.fork (.fork (.fork (.fork (.tip 800) (.tip
    24561)) (.tip 12864)) (.fork (.tip 6816) (.tip 18721))) (.fork (.fork (.fork (.tip 3728) (.tip
    27552)) (.tip 15793)) (.fork (.tip 9904) (.tip 21616)))) (.fork (.fork (.fork (.fork (.tip 2288)
    (.tip 26096)) (.tip 14416)) (.fork (.tip 8481) (.tip 20145))) (.fork (.fork (.fork (.tip 5392)
    (.tip 29008)) (.tip 17249)) (.fork (.tip 11360) (.tip 23120)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 400) (.tip 24224)) (.tip 12512)) (.fork (.fork (.tip 6401) (.tip 30209))
    (.tip 18384))) (.fork (.fork (.fork (.tip 3361) (.tip 27184)) (.tip 15456)) (.fork (.tip 9553)
    (.tip 21264)))) (.fork (.fork (.fork (.fork (.tip 1857) (.tip 25744)) (.tip 14048)) (.fork (.tip
    8064) (.tip 19792))) (.fork (.fork (.fork (.tip 4961) (.tip 28640)) (.tip 16880)) (.fork (.tip
    11008) (.tip 22752))))) (.fork (.fork (.fork (.fork (.fork (.tip 1152) (.tip 24960)) (.tip
    13280)) (.fork (.tip 7216) (.tip 19088))) (.fork (.fork (.fork (.tip 4160) (.tip 27921)) (.tip
    16161)) (.fork (.tip 10257) (.tip 21984)))) (.fork (.fork (.fork (.fork (.tip 2657) (.tip
    26448)) (.tip 14768)) (.fork (.tip 8848) (.tip 20481))) (.fork (.fork (.fork (.tip 5728) (.tip
    29392)) (.tip 17696)) (.fork (.tip 11713) (.tip 23472))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 240) (.tip 24049)) (.tip 12304)) (.fork (.fork (.tip 6240) (.tip 30016))
    (.tip 18208))) (.fork (.fork (.fork (.tip 3200) (.tip 26992)) (.tip 15265)) (.fork (.tip 9377)
    (.tip 21056)))) (.fork (.fork (.fork (.fork (.tip 1696) (.tip 25536)) (.tip 13857)) (.fork (.tip
    7840) (.tip 19616))) (.fork (.fork (.fork (.tip 4784) (.tip 28432)) (.tip 16704)) (.fork (.tip
    10816) (.tip 22497))))) (.fork (.fork (.fork (.fork (.fork (.tip 976) (.tip 24784)) (.tip
    13057)) (.fork (.tip 7008) (.tip 18912))) (.fork (.fork (.fork (.tip 3937) (.tip 27728)) (.tip
    15969)) (.fork (.tip 10080) (.tip 21792)))) (.fork (.fork (.fork (.fork (.tip 2465) (.tip
    26288)) (.tip 14592)) (.fork (.tip 8656) (.tip 20320))) (.fork (.fork (.fork (.tip 5552) (.tip
    29216)) (.tip 17488)) (.fork (.tip 11536) (.tip 23296)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 608) (.tip 24385)) (.tip 12673)) (.fork (.tip 6624) (.tip 18544))) (.fork (.fork
    (.fork (.tip 3537) (.tip 27361)) (.tip 15617)) (.fork (.tip 9728) (.tip 21440)))) (.fork (.fork
    (.fork (.fork (.tip 2080) (.tip 25920)) (.tip 14224)) (.fork (.tip 8272) (.tip 19969))) (.fork
    (.fork (.fork (.tip 5200) (.tip 28816)) (.tip 17088)) (.fork (.tip 11184) (.tip 22945)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 1344) (.tip 25136)) (.tip 13473)) (.fork (.tip 7440)
    (.tip 19248))) (.fork (.fork (.fork (.tip 4368) (.tip 28096)) (.tip 16352)) (.fork (.tip 10432)
    (.tip 22145)))) (.fork (.fork (.fork (.fork (.tip 2864) (.tip 26625)) (.tip 14929)) (.fork (.tip
    9041) (.tip 20657))) (.fork (.fork (.fork (.tip 5889) (.tip 29569)) (.tip 17872)) (.fork (.tip
    11904) (.tip 23696)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 145)
    (.tip 23968)) (.tip 12193)) (.fork (.fork (.tip 6145) (.tip 29888)) (.tip 18128))) (.fork (.fork
    (.fork (.tip 3120) (.tip 26896)) (.tip 15184)) (.fork (.tip 9297) (.tip 20944)))) (.fork (.fork
    (.fork (.fork (.tip 1600) (.tip 25440)) (.tip 13777)) (.fork (.tip 7744) (.tip 19520))) (.fork
    (.fork (.fork (.tip 4688) (.tip 28352)) (.tip 16609)) (.fork (.tip 10720) (.tip 22416)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 896) (.tip 24656)) (.tip 12960)) (.fork (.tip 6896)
    (.tip 18816))) (.fork (.fork (.fork (.tip 3840) (.tip 27648)) (.tip 15873)) (.fork (.tip 10000)
    (.tip 21696)))) (.fork (.fork (.fork (.fork (.tip 2369) (.tip 26192)) (.tip 14497)) (.fork (.tip
    8576) (.tip 20225))) (.fork (.fork (.fork (.tip 5472) (.tip 29120)) (.tip 17376)) (.fork (.tip
    11441) (.tip 23216)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 512) (.tip 24305))
    (.tip 12593)) (.fork (.tip 6512) (.tip 18464))) (.fork (.fork (.fork (.tip 3456) (.tip 27265))
    (.tip 15536)) (.fork (.tip 9633) (.tip 21344)))) (.fork (.fork (.fork (.fork (.tip 1968) (.tip
    25840)) (.tip 14128)) (.fork (.tip 8161) (.tip 19889))) (.fork (.fork (.fork (.tip 5088) (.tip
    28736)) (.tip 16960)) (.fork (.tip 11088) (.tip 22864))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 1232) (.tip 25040)) (.tip 13376)) (.fork (.tip 7328) (.tip 19168))) (.fork (.fork (.fork
    (.tip 4257) (.tip 28001)) (.tip 16256)) (.fork (.tip 10352) (.tip 22065)))) (.fork (.fork (.fork
    (.fork (.tip 2753) (.tip 26529)) (.tip 14848)) (.fork (.tip 8944) (.tip 20576))) (.fork (.fork
    (.fork (.tip 5808) (.tip 29488)) (.tip 17776)) (.fork (.tip 11808) (.tip 23584))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 320) (.tip 24129)) (.tip 12416)) (.fork (.fork
    (.tip 6321) (.tip 30112)) (.tip 18289))) (.fork (.fork (.fork (.tip 3281) (.tip 27088)) (.tip
    15376)) (.fork (.tip 9472) (.tip 21153)))) (.fork (.fork (.fork (.fork (.tip 1776) (.tip 25633))
    (.tip 13952)) (.fork (.tip 7952) (.tip 19696))) (.fork (.fork (.fork (.tip 4880) (.tip 28544))
    (.tip 16785)) (.fork (.tip 10912) (.tip 22624))))) (.fork (.fork (.fork (.fork (.fork (.tip
    1057) (.tip 24865)) (.tip 13168)) (.fork (.tip 7105) (.tip 18992))) (.fork (.fork (.fork (.tip
    4064) (.tip 27824)) (.tip 16065)) (.fork (.tip 10176) (.tip 21889)))) (.fork (.fork (.fork
    (.fork (.tip 2576) (.tip 26368)) (.tip 14672)) (.fork (.tip 8752) (.tip 20401))) (.fork (.fork
    (.fork (.tip 5648) (.tip 29312)) (.tip 17584)) (.fork (.tip 11617) (.tip 23377)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 689) (.tip 24480)) (.tip 12768)) (.fork (.tip 6720)
    (.tip 18640))) (.fork (.fork (.fork (.tip 3632) (.tip 27457)) (.tip 15712)) (.fork (.tip 9808)
    (.tip 21520)))) (.fork (.fork (.fork (.fork (.tip 2177) (.tip 26000)) (.tip 14320)) (.fork (.tip
    8368) (.tip 20064))) (.fork (.fork (.fork (.tip 5296) (.tip 28912)) (.tip 17168)) (.fork (.tip
    11280) (.tip 23040))))) (.fork (.fork (.fork (.fork (.fork (.tip 1424) (.tip 25216)) (.tip
    13584)) (.fork (.tip 7552) (.tip 19344))) (.fork (.fork (.fork (.tip 4480) (.tip 28177)) (.tip
    16432)) (.fork (.tip 10528) (.tip 22240)))) (.fork (.fork (.fork (.fork (.tip 2944) (.tip
    26721)) (.tip 15024)) (.fork (.tip 9121) (.tip 20737))) (.fork (.fork (.fork (.tip 5984) (.tip
    29680)) (.tip 17952)) (.fork (.tip 11984) (.tip 23793))))))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1) (.tip 23825)) (.tip 12032)) (.fork
    (.fork (.tip 6016) (.tip 29712)) (.tip 17984))) (.fork (.fork (.fork (.tip 2976) (.tip 26753))
    (.tip 15041)) (.fork (.tip 9168) (.tip 20784)))) (.fork (.fork (.fork (.fork (.tip 1456) (.tip
    25248)) (.tip 13616)) (.fork (.tip 7584) (.tip 19361))) (.fork (.fork (.fork (.tip 4512) (.tip
    28208)) (.tip 16480)) (.fork (.tip 10560) (.tip 22272))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 736) (.tip 24512)) (.tip 12800)) (.fork (.tip 6753) (.tip 18672))) (.fork (.fork (.fork
    (.tip 3664) (.tip 27489)) (.tip 15744)) (.fork (.tip 9840) (.tip 21553)))) (.fork (.fork (.fork
    (.fork (.tip 2224) (.tip 26033)) (.tip 14352)) (.fork (.tip 8416) (.tip 20096))) (.fork (.fork
    (.fork (.tip 5329) (.tip 28929)) (.tip 17200)) (.fork (.tip 11312) (.tip 23072)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 352) (.tip 24176)) (.tip 12448)) (.fork (.fork (.tip
    6352) (.tip 30145)) (.tip 18320))) (.fork (.fork (.fork (.tip 3312) (.tip 27120)) (.tip 15393))
    (.fork (.tip 9504) (.tip 21200)))) (.fork (.fork (.fork (.fork (.tip 1808) (.tip 25680)) (.tip
    13985)) (.fork (.tip 8000) (.tip 19744))) (.fork (.fork (.fork (.tip 4912) (.tip 28576)) (.tip
    16816)) (.fork (.tip 10944) (.tip 22672))))) (.fork (.fork (.fork (.fork (.fork (.tip 1089)
    (.tip 24912)) (.tip 13216)) (.fork (.tip 7152) (.tip 19025))) (.fork (.fork (.fork (.tip 4096)
    (.tip 27856)) (.tip 16097)) (.fork (.tip 10208) (.tip 21936)))) (.fork (.fork (.fork (.fork
    (.tip 2608) (.tip 26400)) (.tip 14704)) (.fork (.tip 8784) (.tip 20432))) (.fork (.fork (.fork
    (.tip 5665) (.tip 29344)) (.tip 17632)) (.fork (.tip 11649) (.tip 23408))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 177) (.tip 24000)) (.tip 12240)) (.fork (.fork (.tip
    6192) (.tip 29936)) (.tip 18160))) (.fork (.fork (.fork (.tip 3137) (.tip 26944)) (.tip 15216))
    (.fork (.tip 9328) (.tip 20992)))) (.fork (.fork (.fork (.fork (.tip 1633) (.tip 25473)) (.tip
    13808)) (.fork (.tip 7776) (.tip 19552))) (.fork (.fork (.fork (.tip 4720) (.tip 28384)) (.tip
    16656)) (.fork (.tip 10752) (.tip 22433))))) (.fork (.fork (.fork (.fork (.fork (.tip 928) (.tip
    24704)) (.tip 12993)) (.fork (.tip 6944) (.tip 18848))) (.fork (.fork (.fork (.tip 3872) (.tip
    27680)) (.tip 15905)) (.fork (.tip 10032) (.tip 21728)))) (.fork (.fork (.fork (.fork (.tip
    2416) (.tip 26225)) (.tip 14529)) (.fork (.tip 8608) (.tip 20272))) (.fork (.fork (.fork (.tip
    5504) (.tip 29152)) (.tip 17424)) (.fork (.tip 11472) (.tip 23233)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 545) (.tip 24336)) (.tip 12624)) (.fork (.tip 6560) (.tip 18496)))
    (.fork (.fork (.fork (.tip 3488) (.tip 27312)) (.tip 15569)) (.fork (.tip 9680) (.tip 21377))))
    (.fork (.fork (.fork (.fork (.tip 2016) (.tip 25857)) (.tip 14176)) (.fork (.tip 8208) (.tip
    19920))) (.fork (.fork (.fork (.tip 5121) (.tip 28768)) (.tip 17008)) (.fork (.tip 11136) (.tip
    22896))))) (.fork (.fork (.fork (.fork (.fork (.tip 1280) (.tip 25073)) (.tip 13409)) (.fork
    (.tip 7376) (.tip 19200))) (.fork (.fork (.fork (.tip 4304) (.tip 28048)) (.tip 16288)) (.fork
    (.tip 10369) (.tip 22096)))) (.fork (.fork (.fork (.fork (.tip 2800) (.tip 26576)) (.tip 14880))
    (.fork (.tip 8992) (.tip 20608))) (.fork (.fork (.fork (.tip 5840) (.tip 29505)) (.tip 17809))
    (.fork (.tip 11840) (.tip 23617)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 96) (.tip 23920)) (.tip 12129)) (.fork (.fork (.tip 6096) (.tip 29824)) (.tip 18065)))
    (.fork (.fork (.fork (.tip 3057) (.tip 26848)) (.tip 15136)) (.fork (.tip 9248) (.tip 20880))))
    (.fork (.fork (.fork (.fork (.tip 1537) (.tip 25360)) (.tip 13728)) (.fork (.tip 7681) (.tip
    19456))) (.fork (.fork (.fork (.tip 4640) (.tip 28289)) (.tip 16561)) (.fork (.tip 10657) (.tip
    22353))))) (.fork (.fork (.fork (.fork (.fork (.tip 833) (.tip 24592)) (.tip 12896)) (.fork
    (.tip 6848) (.tip 18753))) (.fork (.fork (.fork (.tip 3760) (.tip 27584)) (.tip 15824)) (.fork
    (.tip 9937) (.tip 21633)))) (.fork (.fork (.fork (.fork (.tip 2320) (.tip 26128)) (.tip 14448))
    (.fork (.tip 8513) (.tip 20176))) (.fork (.fork (.fork (.tip 5409) (.tip 29056)) (.tip 17296))
    (.fork (.tip 11392) (.tip 23153)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 432) (.tip
    24256)) (.tip 12544)) (.fork (.fork (.tip 6448) (.tip 30256)) (.tip 18416))) (.fork (.fork
    (.fork (.tip 3408) (.tip 27216)) (.tip 15488)) (.fork (.tip 9584) (.tip 21281)))) (.fork (.fork
    (.fork (.fork (.tip 1904) (.tip 25777)) (.tip 14080)) (.fork (.tip 8097) (.tip 19824))) (.fork
    (.fork (.fork (.tip 5008) (.tip 28673)) (.tip 16897)) (.fork (.tip 11040) (.tip 22800)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 1184) (.tip 24992)) (.tip 13312)) (.fork (.tip 7264)
    (.tip 19105))) (.fork (.fork (.fork (.tip 4193) (.tip 27952)) (.tip 16193)) (.fork (.tip 10289)
    (.tip 22016)))) (.fork (.fork (.fork (.fork (.tip 2704) (.tip 26480)) (.tip 14785)) (.fork (.tip
    8880) (.tip 20528))) (.fork (.fork (.fork (.tip 5760) (.tip 29425)) (.tip 17728)) (.fork (.tip
    11745) (.tip 23520))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 257) (.tip
    24080)) (.tip 12352)) (.fork (.fork (.tip 6272) (.tip 30048)) (.tip 18240))) (.fork (.fork
    (.fork (.tip 3232) (.tip 27024)) (.tip 15312)) (.fork (.tip 9424) (.tip 21089)))) (.fork (.fork
    (.fork (.fork (.tip 1728) (.tip 25568)) (.tip 13889)) (.fork (.tip 7888) (.tip 19648))) (.fork
    (.fork (.fork (.tip 4816) (.tip 28480)) (.tip 16736)) (.fork (.tip 10848) (.tip 22544)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 1009) (.tip 24816)) (.tip 13104)) (.fork (.tip 7040)
    (.tip 18944))) (.fork (.fork (.fork (.tip 3984) (.tip 27776)) (.tip 16016)) (.fork (.tip 10112)
    (.tip 21825)))) (.fork (.fork (.fork (.fork (.tip 2512) (.tip 26305)) (.tip 14624)) (.fork (.tip
    8688) (.tip 20352))) (.fork (.fork (.fork (.tip 5585) (.tip 29249)) (.tip 17520)) (.fork (.tip
    11568) (.tip 23328)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 640) (.tip 24432))
    (.tip 12720)) (.fork (.tip 6656) (.tip 18576))) (.fork (.fork (.fork (.tip 3569) (.tip 27393))
    (.tip 15664)) (.fork (.tip 9760) (.tip 21472)))) (.fork (.fork (.fork (.fork (.tip 2113) (.tip
    25952)) (.tip 14256)) (.fork (.tip 8304) (.tip 20016))) (.fork (.fork (.fork (.tip 5232) (.tip
    28849)) (.tip 17120)) (.fork (.tip 11217) (.tip 22992))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 1376) (.tip 25153)) (.tip 13520)) (.fork (.tip 7488) (.tip 19281))) (.fork (.fork (.fork
    (.tip 4400) (.tip 28128)) (.tip 16384)) (.fork (.tip 10465) (.tip 22192)))) (.fork (.fork (.fork
    (.fork (.tip 2896) (.tip 26657)) (.tip 14961)) (.fork (.tip 9072) (.tip 20688))) (.fork (.fork
    (.fork (.tip 5921) (.tip 29616)) (.tip 17904)) (.fork (.tip 11936) (.tip 23744))))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 48) (.tip 23872)) (.tip 12080))
    (.fork (.fork (.tip 6064) (.tip 29761)) (.tip 18032))) (.fork (.fork (.fork (.tip 3024) (.tip
    26800)) (.tip 15088)) (.fork (.tip 9200) (.tip 20832)))) (.fork (.fork (.fork (.fork (.tip 1504)
    (.tip 25296)) (.tip 13665)) (.fork (.tip 7632) (.tip 19408))) (.fork (.fork (.fork (.tip 4576)
    (.tip 28256)) (.tip 16513)) (.fork (.tip 10608) (.tip 22305))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 784) (.tip 24560)) (.tip 12848)) (.fork (.tip 6801) (.tip 18720))) (.fork (.fork
    (.fork (.tip 3712) (.tip 27536)) (.tip 15792)) (.fork (.tip 9888) (.tip 21600)))) (.fork (.fork
    (.fork (.fork (.tip 2272) (.tip 26080)) (.tip 14400)) (.fork (.tip 8480) (.tip 20144))) (.fork
    (.fork (.fork (.tip 5376) (.tip 28992)) (.tip 17248)) (.fork (.tip 11344) (.tip 23105))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 385) (.tip 24208)) (.tip 12496)) (.fork (.fork
    (.tip 6400) (.tip 30208)) (.tip 18368))) (.fork (.fork (.fork (.tip 3360) (.tip 27168)) (.tip
    15441)) (.fork (.tip 9552) (.tip 21248)))) (.fork (.fork (.fork (.fork (.tip 1856) (.tip 25729))
    (.tip 14032)) (.fork (.tip 8048) (.tip 19777))) (.fork (.fork (.fork (.tip 4960) (.tip 28624))
    (.tip 16864)) (.fork (.tip 10992) (.tip 22736))))) (.fork (.fork (.fork (.fork (.fork (.tip
    1136) (.tip 24945)) (.tip 13264)) (.fork (.tip 7201) (.tip 19072))) (.fork (.fork (.fork (.tip
    4144) (.tip 27920)) (.tip 16160)) (.fork (.tip 10256) (.tip 21968)))) (.fork (.fork (.fork
    (.fork (.tip 2656) (.tip 26433)) (.tip 14752)) (.fork (.tip 8833) (.tip 20480))) (.fork (.fork
    (.fork (.tip 5713) (.tip 29377)) (.tip 17680)) (.fork (.tip 11712) (.tip 23457))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 224) (.tip 24048)) (.tip 12289)) (.fork (.fork
    (.tip 6224) (.tip 30000)) (.tip 18193))) (.fork (.fork (.fork (.tip 3185) (.tip 26977)) (.tip
    15264)) (.fork (.tip 9376) (.tip 21040)))) (.fork (.fork (.fork (.fork (.tip 1680) (.tip 25521))
    (.tip 13856)) (.fork (.tip 7824) (.tip 19600))) (.fork (.fork (.fork (.tip 4768) (.tip 28417))
    (.tip 16689)) (.fork (.tip 10800) (.tip 22496))))) (.fork (.fork (.fork (.fork (.fork (.tip 961)
    (.tip 24768)) (.tip 13056)) (.fork (.tip 6992) (.tip 18896))) (.fork (.fork (.fork (.tip 3936)
    (.tip 27713)) (.tip 15968)) (.fork (.tip 10064) (.tip 21776)))) (.fork (.fork (.fork (.fork
    (.tip 2464) (.tip 26272)) (.tip 14576)) (.fork (.tip 8641) (.tip 20304))) (.fork (.fork (.fork
    (.tip 5537) (.tip 29200)) (.tip 17472)) (.fork (.tip 11520) (.tip 23281)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 592) (.tip 24384)) (.tip 12672)) (.fork (.tip 6608) (.tip
    18529))) (.fork (.fork (.fork (.tip 3536) (.tip 27360)) (.tip 15616)) (.fork (.tip 9712) (.tip
    21425)))) (.fork (.fork (.fork (.fork (.tip 2064) (.tip 25905)) (.tip 14209)) (.fork (.tip 8256)
    (.tip 19968))) (.fork (.fork (.fork (.tip 5184) (.tip 28801)) (.tip 17072)) (.fork (.tip 11169)
    (.tip 22944))))) (.fork (.fork (.fork (.fork (.fork (.tip 1328) (.tip 25120)) (.tip 13472))
    (.fork (.tip 7425) (.tip 19233))) (.fork (.fork (.fork (.tip 4352) (.tip 28080)) (.tip 16336))
    (.fork (.tip 10416) (.tip 22144)))) (.fork (.fork (.fork (.fork (.tip 2848) (.tip 26624)) (.tip
    14928)) (.fork (.tip 9040) (.tip 20656))) (.fork (.fork (.fork (.tip 5888) (.tip 29568)) (.tip
    17856)) (.fork (.tip 11888) (.tip 23680)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 144) (.tip 23952)) (.tip 12192)) (.fork (.fork (.tip 6144) (.tip 29872)) (.tip
    18112))) (.fork (.fork (.fork (.tip 3104) (.tip 26881)) (.tip 15169)) (.fork (.tip 9296) (.tip
    20929)))) (.fork (.fork (.fork (.fork (.tip 1584) (.tip 25424)) (.tip 13776)) (.fork (.tip 7729)
    (.tip 19504))) (.fork (.fork (.fork (.tip 4673) (.tip 28337)) (.tip 16608)) (.fork (.tip 10704)
    (.tip 22400))))) (.fork (.fork (.fork (.fork (.fork (.tip 880) (.tip 24640)) (.tip 12944))
    (.fork (.tip 6881) (.tip 18800))) (.fork (.fork (.fork (.tip 3824) (.tip 27632)) (.tip 15872))
    (.fork (.tip 9984) (.tip 21681)))) (.fork (.fork (.fork (.fork (.tip 2368) (.tip 26176)) (.tip
    14496)) (.fork (.tip 8560) (.tip 20224))) (.fork (.fork (.fork (.tip 5457) (.tip 29104)) (.tip
    17360)) (.fork (.tip 11440) (.tip 23200)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    496) (.tip 24304)) (.tip 12592)) (.fork (.tip 6496) (.tip 18448))) (.fork (.fork (.fork (.tip
    3440) (.tip 27264)) (.tip 15521)) (.fork (.tip 9632) (.tip 21329)))) (.fork (.fork (.fork (.fork
    (.tip 1953) (.tip 25824)) (.tip 14113)) (.fork (.tip 8160) (.tip 19888))) (.fork (.fork (.fork
    (.tip 5072) (.tip 28721)) (.tip 16945)) (.fork (.tip 11073) (.tip 22848))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 1217) (.tip 25025)) (.tip 13360)) (.fork (.tip 7312) (.tip 19153)))
    (.fork (.fork (.fork (.tip 4256) (.tip 28000)) (.tip 16240)) (.fork (.tip 10336) (.tip 22064))))
    (.fork (.fork (.fork (.fork (.tip 2752) (.tip 26528)) (.tip 14833)) (.fork (.tip 8929) (.tip
    20560))) (.fork (.fork (.fork (.tip 5793) (.tip 29472)) (.tip 17761)) (.fork (.tip 11792) (.tip
    23568))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 304) (.tip 24128)) (.tip
    12400)) (.fork (.fork (.tip 6320) (.tip 30096)) (.tip 18288))) (.fork (.fork (.fork (.tip 3280)
    (.tip 27072)) (.tip 15360)) (.fork (.tip 9456) (.tip 21152)))) (.fork (.fork (.fork (.fork (.tip
    1761) (.tip 25632)) (.tip 13936)) (.fork (.tip 7937) (.tip 19681))) (.fork (.fork (.fork (.tip
    4864) (.tip 28528)) (.tip 16784)) (.fork (.tip 10896) (.tip 22608))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 1056) (.tip 24864)) (.tip 13152)) (.fork (.tip 7104) (.tip 18977))) (.fork
    (.fork (.fork (.tip 4048) (.tip 27809)) (.tip 16064)) (.fork (.tip 10161) (.tip 21888)))) (.fork
    (.fork (.fork (.fork (.tip 2560) (.tip 26353)) (.tip 14657)) (.fork (.tip 8736) (.tip 20400)))
    (.fork (.fork (.fork (.tip 5632) (.tip 29297)) (.tip 17569)) (.fork (.tip 11616) (.tip
    23376)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 688) (.tip 24465)) (.tip 12752))
    (.fork (.tip 6704) (.tip 18624))) (.fork (.fork (.fork (.tip 3616) (.tip 27456)) (.tip 15696))
    (.fork (.tip 9793) (.tip 21505)))) (.fork (.fork (.fork (.fork (.tip 2176) (.tip 25985)) (.tip
    14305)) (.fork (.tip 8353) (.tip 20048))) (.fork (.fork (.fork (.tip 5281) (.tip 28896)) (.tip
    17153)) (.fork (.tip 11264) (.tip 23025))))) (.fork (.fork (.fork (.fork (.fork (.tip 1409)
    (.tip 25201)) (.tip 13568)) (.fork (.tip 7536) (.tip 19328))) (.fork (.fork (.fork (.tip 4464)
    (.tip 28176)) (.tip 16417)) (.fork (.tip 10512) (.tip 22224)))) (.fork (.fork (.fork (.fork
    (.tip 2929) (.tip 26720)) (.tip 15008)) (.fork (.tip 9120) (.tip 20736))) (.fork (.fork (.fork
    (.tip 5968) (.tip 29664)) (.tip 17936)) (.fork (.tip 11969) (.tip 23792)))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 32) (.tip 23841)) (.tip 12064))
    (.fork (.fork (.tip 6032) (.tip 29744)) (.tip 18000))) (.fork (.fork (.fork (.tip 2992) (.tip
    26784)) (.tip 15072)) (.fork (.tip 9184) (.tip 20801)))) (.fork (.fork (.fork (.fork (.tip 1473)
    (.tip 25280)) (.tip 13648)) (.fork (.tip 7616) (.tip 19392))) (.fork (.fork (.fork (.tip 4544)
    (.tip 28240)) (.tip 16496)) (.fork (.tip 10592) (.tip 22289))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 752) (.tip 24529)) (.tip 12816)) (.fork (.tip 6784) (.tip 18689))) (.fork (.fork
    (.fork (.tip 3681) (.tip 27520)) (.tip 15761)) (.fork (.tip 9857) (.tip 21569)))) (.fork (.fork
    (.fork (.fork (.tip 2241) (.tip 26049)) (.tip 14369)) (.fork (.tip 8448) (.tip 20112))) (.fork
    (.fork (.fork (.tip 5345) (.tip 28960)) (.tip 17217)) (.fork (.tip 11328) (.tip 23089))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 368) (.tip 24192)) (.tip 12480)) (.fork (.fork
    (.tip 6384) (.tip 30176)) (.tip 18352))) (.fork (.fork (.fork (.tip 3344) (.tip 27137)) (.tip
    15424)) (.fork (.tip 9520) (.tip 21217)))) (.fork (.fork (.fork (.fork (.tip 1825) (.tip 25712))
    (.tip 14016)) (.fork (.tip 8032) (.tip 19760))) (.fork (.fork (.fork (.tip 4929) (.tip 28608))
    (.tip 16848)) (.fork (.tip 10960) (.tip 22704))))) (.fork (.fork (.fork (.fork (.fork (.tip
    1120) (.tip 24928)) (.tip 13232)) (.fork (.tip 7184) (.tip 19041))) (.fork (.fork (.fork (.tip
    4128) (.tip 27888)) (.tip 16128)) (.fork (.tip 10225) (.tip 21952)))) (.fork (.fork (.fork
    (.fork (.tip 2625) (.tip 26417)) (.tip 14736)) (.fork (.tip 8816) (.tip 20464))) (.fork (.fork
    (.fork (.tip 5696) (.tip 29361)) (.tip 17648)) (.fork (.tip 11680) (.tip 23440))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 193) (.tip 24016)) (.tip 12272)) (.fork (.fork
    (.tip 6208) (.tip 29968)) (.tip 18176))) (.fork (.fork (.fork (.tip 3168) (.tip 26960)) (.tip
    15233)) (.fork (.tip 9360) (.tip 21024)))) (.fork (.fork (.fork (.fork (.tip 1664) (.tip 25504))
    (.tip 13840)) (.fork (.tip 7808) (.tip 19568))) (.fork (.fork (.fork (.tip 4737) (.tip 28401))
    (.tip 16672)) (.fork (.tip 10768) (.tip 22464))))) (.fork (.fork (.fork (.fork (.fork (.tip 944)
    (.tip 24736)) (.tip 13024)) (.fork (.tip 6960) (.tip 18880))) (.fork (.fork (.fork (.tip 3904)
    (.tip 27696)) (.tip 15936)) (.fork (.tip 10048) (.tip 21745)))) (.fork (.fork (.fork (.fork
    (.tip 2433) (.tip 26241)) (.tip 14560)) (.fork (.tip 8624) (.tip 20288))) (.fork (.fork (.fork
    (.tip 5521) (.tip 29184)) (.tip 17441)) (.fork (.tip 11489) (.tip 23264)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 576) (.tip 24368)) (.tip 12656)) (.fork (.tip 6576) (.tip
    18513))) (.fork (.fork (.fork (.tip 3505) (.tip 27329)) (.tip 15600)) (.fork (.tip 9696) (.tip
    21408)))) (.fork (.fork (.fork (.fork (.tip 2048) (.tip 25888)) (.tip 14192)) (.fork (.tip 8225)
    (.tip 19952))) (.fork (.fork (.fork (.tip 5152) (.tip 28785)) (.tip 17040)) (.fork (.tip 11152)
    (.tip 22928))))) (.fork (.fork (.fork (.fork (.fork (.tip 1296) (.tip 25089)) (.tip 13440))
    (.fork (.tip 7408) (.tip 19217))) (.fork (.fork (.fork (.tip 4321) (.tip 28064)) (.tip 16304))
    (.fork (.tip 10400) (.tip 22128)))) (.fork (.fork (.fork (.fork (.tip 2817) (.tip 26593)) (.tip
    14897)) (.fork (.tip 9008) (.tip 20624))) (.fork (.fork (.fork (.tip 5857) (.tip 29536)) (.tip
    17825)) (.fork (.tip 11872) (.tip 23648)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 113) (.tip 23936)) (.tip 12160)) (.fork (.fork (.tip 6128) (.tip 29840)) (.tip
    18081))) (.fork (.fork (.fork (.tip 3073) (.tip 26864)) (.tip 15152)) (.fork (.tip 9264) (.tip
    20912)))) (.fork (.fork (.fork (.fork (.tip 1568) (.tip 25392)) (.tip 13744)) (.fork (.tip 7712)
    (.tip 19488))) (.fork (.fork (.fork (.tip 4656) (.tip 28320)) (.tip 16592)) (.fork (.tip 10688)
    (.tip 22369))))) (.fork (.fork (.fork (.fork (.fork (.tip 864) (.tip 24624)) (.tip 12928))
    (.fork (.tip 6865) (.tip 18784))) (.fork (.fork (.fork (.tip 3792) (.tip 27600)) (.tip 15841))
    (.fork (.tip 9953) (.tip 21664)))) (.fork (.fork (.fork (.fork (.tip 2337) (.tip 26145)) (.tip
    14465)) (.fork (.tip 8544) (.tip 20208))) (.fork (.fork (.fork (.tip 5440) (.tip 29072)) (.tip
    17328)) (.fork (.tip 11408) (.tip 23169)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    464) (.tip 24272)) (.tip 12560)) (.fork (.tip 6465) (.tip 18432))) (.fork (.fork (.fork (.tip
    3424) (.tip 27233)) (.tip 15505)) (.fork (.tip 9616) (.tip 21312)))) (.fork (.fork (.fork (.fork
    (.tip 1936) (.tip 25793)) (.tip 14096)) (.fork (.tip 8128) (.tip 19856))) (.fork (.fork (.fork
    (.tip 5040) (.tip 28704)) (.tip 16928)) (.fork (.tip 11056) (.tip 22817))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 1200) (.tip 25009)) (.tip 13344)) (.fork (.tip 7296) (.tip 19136)))
    (.fork (.fork (.fork (.tip 4224) (.tip 27984)) (.tip 16224)) (.fork (.tip 10305) (.tip 22032))))
    (.fork (.fork (.fork (.fork (.tip 2721) (.tip 26497)) (.tip 14816)) (.fork (.tip 8912) (.tip
    20544))) (.fork (.fork (.fork (.tip 5777) (.tip 29441)) (.tip 17745)) (.fork (.tip 11776) (.tip
    23536))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 288) (.tip 24112)) (.tip
    12368)) (.fork (.fork (.tip 6288) (.tip 30080)) (.tip 18256))) (.fork (.fork (.fork (.tip 3248)
    (.tip 27041)) (.tip 15329)) (.fork (.tip 9440) (.tip 21120)))) (.fork (.fork (.fork (.fork (.tip
    1744) (.tip 25600)) (.tip 13920)) (.fork (.tip 7920) (.tip 19664))) (.fork (.fork (.fork (.tip
    4833) (.tip 28496)) (.tip 16753)) (.fork (.tip 10864) (.tip 22576))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 1040) (.tip 24848)) (.tip 13121)) (.fork (.tip 7072) (.tip 18960))) (.fork
    (.fork (.fork (.tip 4016) (.tip 27792)) (.tip 16033)) (.fork (.tip 10144) (.tip 21856)))) (.fork
    (.fork (.fork (.fork (.tip 2529) (.tip 26336)) (.tip 14640)) (.fork (.tip 8705) (.tip 20368)))
    (.fork (.fork (.fork (.tip 5601) (.tip 29280)) (.tip 17552)) (.fork (.tip 11585) (.tip
    23345)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 656) (.tip 24448)) (.tip 12736))
    (.fork (.tip 6672) (.tip 18593))) (.fork (.fork (.fork (.tip 3585) (.tip 27424)) (.tip 15680))
    (.fork (.tip 9776) (.tip 21489)))) (.fork (.fork (.fork (.fork (.tip 2144) (.tip 25969)) (.tip
    14288)) (.fork (.tip 8336) (.tip 20032))) (.fork (.fork (.fork (.tip 5264) (.tip 28865)) (.tip
    17136)) (.fork (.tip 11248) (.tip 23008))))) (.fork (.fork (.fork (.fork (.fork (.tip 1392)
    (.tip 25184)) (.tip 13537)) (.fork (.tip 7504) (.tip 19297))) (.fork (.fork (.fork (.tip 4432)
    (.tip 28144)) (.tip 16400)) (.fork (.tip 10496) (.tip 22208)))) (.fork (.fork (.fork (.fork
    (.tip 2912) (.tip 26688)) (.tip 14977)) (.fork (.tip 9104) (.tip 20720))) (.fork (.fork (.fork
    (.tip 5952) (.tip 29633)) (.tip 17920)) (.fork (.tip 11952) (.tip 23760))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 80) (.tip 23889)) (.tip 12112)) (.fork
    (.fork (.tip 6080) (.tip 29792)) (.tip 18048))) (.fork (.fork (.fork (.tip 3040) (.tip 26817))
    (.tip 15105)) (.fork (.tip 9232) (.tip 20864)))) (.fork (.fork (.fork (.fork (.tip 1520) (.tip
    25328)) (.tip 13696)) (.fork (.tip 7664) (.tip 19425))) (.fork (.fork (.fork (.tip 4608) (.tip
    28273)) (.tip 16544)) (.fork (.tip 10640) (.tip 22336))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 816) (.tip 24576)) (.tip 12865)) (.fork (.tip 6817) (.tip 18736))) (.fork (.fork (.fork
    (.tip 3744) (.tip 27553)) (.tip 15808)) (.fork (.tip 9920) (.tip 21617)))) (.fork (.fork (.fork
    (.fork (.tip 2304) (.tip 26097)) (.tip 14432)) (.fork (.tip 8496) (.tip 20160))) (.fork (.fork
    (.fork (.tip 5393) (.tip 29024)) (.tip 17264)) (.fork (.tip 11376) (.tip 23136)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 416) (.tip 24240)) (.tip 12528)) (.fork (.fork (.tip
    6416) (.tip 30224)) (.tip 18385))) (.fork (.fork (.fork (.tip 3376) (.tip 27200)) (.tip 15472))
    (.fork (.tip 9568) (.tip 21265)))) (.fork (.fork (.fork (.fork (.tip 1872) (.tip 25760)) (.tip
    14049)) (.fork (.tip 8080) (.tip 19808))) (.fork (.fork (.fork (.tip 4976) (.tip 28656)) (.tip
    16881)) (.fork (.tip 11009) (.tip 22768))))) (.fork (.fork (.fork (.fork (.fork (.tip 1153)
    (.tip 24961)) (.tip 13281)) (.fork (.tip 7232) (.tip 19089))) (.fork (.fork (.fork (.tip 4176)
    (.tip 27936)) (.tip 16176)) (.fork (.tip 10272) (.tip 22000)))) (.fork (.fork (.fork (.fork
    (.tip 2672) (.tip 26464)) (.tip 14769)) (.fork (.tip 8864) (.tip 20496))) (.fork (.fork (.fork
    (.tip 5729) (.tip 29408)) (.tip 17697)) (.fork (.tip 11728) (.tip 23488))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 241) (.tip 24064)) (.tip 12320)) (.fork (.fork (.tip
    6256) (.tip 30017)) (.tip 18224))) (.fork (.fork (.fork (.tip 3216) (.tip 27008)) (.tip 15280))
    (.fork (.tip 9392) (.tip 21072)))) (.fork (.fork (.fork (.fork (.tip 1697) (.tip 25537)) (.tip
    13872)) (.fork (.tip 7856) (.tip 19617))) (.fork (.fork (.fork (.tip 4800) (.tip 28448)) (.tip
    16720)) (.fork (.tip 10817) (.tip 22512))))) (.fork (.fork (.fork (.fork (.fork (.tip 992) (.tip
    24800)) (.tip 13072)) (.fork (.tip 7009) (.tip 18913))) (.fork (.fork (.fork (.tip 3952) (.tip
    27744)) (.tip 15984)) (.fork (.tip 10081) (.tip 21808)))) (.fork (.fork (.fork (.fork (.tip
    2480) (.tip 26289)) (.tip 14593)) (.fork (.tip 8672) (.tip 20336))) (.fork (.fork (.fork (.tip
    5568) (.tip 29232)) (.tip 17504)) (.fork (.tip 11552) (.tip 23297)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 609) (.tip 24400)) (.tip 12688)) (.fork (.tip 6625) (.tip 18560)))
    (.fork (.fork (.fork (.tip 3552) (.tip 27376)) (.tip 15632)) (.fork (.tip 9744) (.tip 21441))))
    (.fork (.fork (.fork (.fork (.tip 2096) (.tip 25921)) (.tip 14240)) (.fork (.tip 8288) (.tip
    19984))) (.fork (.fork (.fork (.tip 5216) (.tip 28832)) (.tip 17089)) (.fork (.tip 11200) (.tip
    22960))))) (.fork (.fork (.fork (.fork (.fork (.tip 1345) (.tip 25137)) (.tip 13488)) (.fork
    (.tip 7456) (.tip 19264))) (.fork (.fork (.fork (.tip 4384) (.tip 28112)) (.tip 16353)) (.fork
    (.tip 10448) (.tip 22160)))) (.fork (.fork (.fork (.fork (.tip 2865) (.tip 26640)) (.tip 14944))
    (.fork (.tip 9056) (.tip 20672))) (.fork (.fork (.fork (.tip 5904) (.tip 29584)) (.tip 17873))
    (.fork (.tip 11905) (.tip 23712)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 160) (.tip 23984)) (.tip 12208)) (.fork (.fork (.tip 6160) (.tip 29904)) (.tip 18129)))
    (.fork (.fork (.fork (.tip 3121) (.tip 26912)) (.tip 15200)) (.fork (.tip 9312) (.tip 20960))))
    (.fork (.fork (.fork (.fork (.tip 1616) (.tip 25456)) (.tip 13792)) (.fork (.tip 7745) (.tip
    19521))) (.fork (.fork (.fork (.tip 4704) (.tip 28353)) (.tip 16624)) (.fork (.tip 10721) (.tip
    22417))))) (.fork (.fork (.fork (.fork (.fork (.tip 897) (.tip 24672)) (.tip 12976)) (.fork
    (.tip 6912) (.tip 18817))) (.fork (.fork (.fork (.tip 3841) (.tip 27649)) (.tip 15888)) (.fork
    (.tip 10001) (.tip 21697)))) (.fork (.fork (.fork (.fork (.tip 2384) (.tip 26208)) (.tip 14512))
    (.fork (.tip 8577) (.tip 20240))) (.fork (.fork (.fork (.tip 5473) (.tip 29121)) (.tip 17392))
    (.fork (.tip 11456) (.tip 23217)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 528) (.tip
    24320)) (.tip 12608)) (.fork (.tip 6528) (.tip 18480))) (.fork (.fork (.fork (.tip 3472) (.tip
    27280)) (.tip 15552)) (.fork (.tip 9648) (.tip 21360)))) (.fork (.fork (.fork (.fork (.tip 1984)
    (.tip 25841)) (.tip 14144)) (.fork (.tip 8176) (.tip 19904))) (.fork (.fork (.fork (.tip 5104)
    (.tip 28737)) (.tip 16976)) (.fork (.tip 11104) (.tip 22880))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 1248) (.tip 25056)) (.tip 13392)) (.fork (.tip 7344) (.tip 19169))) (.fork (.fork
    (.fork (.tip 4272) (.tip 28016)) (.tip 16257)) (.fork (.tip 10353) (.tip 22080)))) (.fork (.fork
    (.fork (.fork (.tip 2768) (.tip 26544)) (.tip 14849)) (.fork (.tip 8960) (.tip 20592))) (.fork
    (.fork (.fork (.tip 5824) (.tip 29489)) (.tip 17792)) (.fork (.tip 11809) (.tip 23600)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 321) (.tip 24144)) (.tip 12417)) (.fork
    (.fork (.tip 6336) (.tip 30128)) (.tip 18304))) (.fork (.fork (.fork (.tip 3296) (.tip 27104))
    (.tip 15377)) (.fork (.tip 9488) (.tip 21168)))) (.fork (.fork (.fork (.fork (.tip 1792) (.tip
    25648)) (.tip 13968)) (.fork (.tip 7968) (.tip 19712))) (.fork (.fork (.fork (.tip 4896) (.tip
    28545)) (.tip 16800)) (.fork (.tip 10913) (.tip 22640))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 1072) (.tip 24880)) (.tip 13184)) (.fork (.tip 7120) (.tip 19008))) (.fork (.fork (.fork
    (.tip 4065) (.tip 27840)) (.tip 16080)) (.fork (.tip 10177) (.tip 21904)))) (.fork (.fork (.fork
    (.fork (.tip 2592) (.tip 26369)) (.tip 14688)) (.fork (.tip 8768) (.tip 20416))) (.fork (.fork
    (.fork (.tip 5649) (.tip 29313)) (.tip 17600)) (.fork (.tip 11632) (.tip 23392)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 704) (.tip 24481)) (.tip 12784)) (.fork (.tip 6736)
    (.tip 18656))) (.fork (.fork (.fork (.tip 3633) (.tip 27472)) (.tip 15728)) (.fork (.tip 9824)
    (.tip 21536)))) (.fork (.fork (.fork (.fork (.tip 2192) (.tip 26016)) (.tip 14336)) (.fork (.tip
    8384) (.tip 20080))) (.fork (.fork (.fork (.tip 5312) (.tip 28913)) (.tip 17184)) (.fork (.tip
    11281) (.tip 23041))))) (.fork (.fork (.fork (.fork (.fork (.tip 1440) (.tip 25217)) (.tip
    13600)) (.fork (.tip 7553) (.tip 19345))) (.fork (.fork (.fork (.tip 4481) (.tip 28192)) (.tip
    16448)) (.fork (.tip 10529) (.tip 22256)))) (.fork (.fork (.fork (.fork (.tip 2960) (.tip
    26736)) (.tip 15025)) (.fork (.tip 9136) (.tip 20752))) (.fork (.fork (.fork (.tip 5985) (.tip
    29696)) (.tip 17968)) (.fork (.tip 12000) (.tip 23808)))))))))))) σ)
  numSlots := 2602
  kept := Store.get step25Kept
  numPivots := 934
  pivot := Store.get step25Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 10) (.tip 1327)) (.tip 915)) (.fork (.fork (.tip 2221) (.tip 2157))
    (.tip 614))) (.fork (.fork (.fork (.tip 2303) (.tip 2689)) (.tip 244)) (.fork (.tip 663) (.tip
    2245)))) (.fork (.fork (.fork (.fork (.tip 90) (.tip 1084)) (.tip 1092)) (.fork (.tip 1652)
    (.tip 1021))) (.fork (.fork (.fork (.tip 2768) (.tip 2019)) (.tip 1628)) (.fork (.tip 1793)
    (.tip 518))))) (.fork (.fork (.fork (.fork (.fork (.tip 344) (.tip 2576)) (.tip 962)) (.fork
    (.tip 1786) (.tip 1380))) (.fork (.fork (.fork (.tip 2017) (.tip 394)) (.tip 1409)) (.fork (.tip
    750) (.tip 1033)))) (.fork (.fork (.fork (.fork (.tip 180) (.tip 1630)) (.tip 1149)) (.fork
    (.tip 615) (.tip 2201))) (.fork (.fork (.fork (.tip 124) (.tip 1762)) (.tip 1284)) (.fork (.tip
    2527) (.tip 1707)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 101) (.tip 751)) (.tip
    1661)) (.fork (.fork (.tip 447) (.tip 1561)) (.tip 1359))) (.fork (.fork (.fork (.tip 252) (.tip
    1847)) (.tip 2086)) (.fork (.tip 1574) (.tip 1590)))) (.fork (.fork (.fork (.fork (.tip 132)
    (.tip 1827)) (.tip 130)) (.fork (.tip 564) (.tip 1461))) (.fork (.fork (.fork (.tip 354) (.tip
    2055)) (.tip 1260)) (.fork (.tip 2756) (.tip 1883))))) (.fork (.fork (.fork (.fork (.fork (.tip
    2008) (.tip 755)) (.tip 686)) (.fork (.tip 492) (.tip 217))) (.fork (.fork (.fork (.tip 2774)
    (.tip 1986)) (.tip 2698)) (.fork (.tip 1483) (.tip 94)))) (.fork (.fork (.fork (.fork (.tip 210)
    (.tip 1340)) (.tip 1173)) (.fork (.tip 642) (.tip 1521))) (.fork (.fork (.fork (.tip 79) (.tip
    779)) (.tip 2426)) (.fork (.tip 1657) (.tip 1731))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 9) (.tip 1742)) (.tip 939)) (.fork (.fork (.tip 256) (.tip 398)) (.tip
    941))) (.fork (.fork (.fork (.tip 2167) (.tip 319)) (.tip 2540)) (.fork (.tip 684) (.tip 734))))
    (.fork (.fork (.fork (.fork (.tip 1279) (.tip 2065)) (.tip 1113)) (.fork (.tip 671) (.tip
    1028))) (.fork (.fork (.fork (.tip 339) (.tip 1454)) (.tip 1257)) (.fork (.tip 2339) (.tip
    169))))) (.fork (.fork (.fork (.fork (.fork (.tip 569) (.tip 749)) (.tip 910)) (.fork (.tip 477)
    (.tip 1319))) (.fork (.fork (.fork (.tip 1364) (.tip 2783)) (.tip 2335)) (.fork (.tip 817) (.tip
    1835)))) (.fork (.fork (.fork (.fork (.tip 1864) (.tip 1051)) (.tip 1405)) (.fork (.tip 200)
    (.tip 1506))) (.fork (.fork (.fork (.tip 656) (.tip 641)) (.tip 479)) (.fork (.tip 852) (.tip
    2482)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 175) (.tip 1782)) (.tip 978)) (.fork
    (.tip 626) (.tip 2450))) (.fork (.fork (.fork (.tip 2402) (.tip 1956)) (.tip 442)) (.fork (.tip
    729) (.tip 2725)))) (.fork (.fork (.fork (.fork (.tip 156) (.tip 535)) (.tip 1140)) (.fork (.tip
    588) (.tip 1470))) (.fork (.fork (.fork (.tip 76) (.tip 1271)) (.tip 2123)) (.fork (.tip 1654)
    (.tip 1692))))) (.fork (.fork (.fork (.fork (.fork (.tip 830) (.tip 1684)) (.tip 871)) (.fork
    (.tip 2468) (.tip 305))) (.fork (.fork (.fork (.tip 318) (.tip 2004)) (.tip 2237)) (.fork (.tip
    2590) (.tip 1659)))) (.fork (.fork (.fork (.fork (.tip 2279) (.tip 1902)) (.tip 715)) (.fork
    (.tip 1066) (.tip 485))) (.fork (.fork (.fork (.tip 1352) (.tip 2680)) (.tip 1708)) (.fork (.tip
    891) (.tip 2422)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 2258)
    (.tip 2683)) (.tip 295)) (.fork (.fork (.tip 435) (.tip 1757)) (.tip 1513))) (.fork (.fork
    (.fork (.tip 2320) (.tip 2648)) (.tip 1811)) (.fork (.tip 1733) (.tip 1560)))) (.fork (.fork
    (.fork (.fork (.tip 1696) (.tip 2341)) (.tip 467)) (.fork (.tip 589) (.tip 1828))) (.fork (.fork
    (.fork (.tip 1040) (.tip 1153)) (.tip 2032)) (.fork (.tip 2737) (.tip 1036))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 178) (.tip 2684)) (.tip 2135)) (.fork (.tip 976) (.tip 1519))) (.fork
    (.fork (.fork (.tip 279) (.tip 2033)) (.tip 923)) (.fork (.tip 2227) (.tip 1243)))) (.fork
    (.fork (.fork (.fork (.tip 189) (.tip 422)) (.tip 1155)) (.fork (.tip 196) (.tip 1497))) (.fork
    (.fork (.fork (.tip 796) (.tip 562)) (.tip 1991)) (.fork (.tip 2063) (.tip 2641)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 353)) (.tip 1223)) (.fork (.fork (.tip 587)
    (.tip 2199)) (.tip 2314))) (.fork (.fork (.fork (.tip 2012) (.tip 1947)) (.tip 1085)) (.fork
    (.tip 720) (.tip 1321)))) (.fork (.fork (.fork (.fork (.tip 144) (.tip 1836)) (.tip 1588))
    (.fork (.tip 982) (.tip 1467))) (.fork (.fork (.fork (.tip 2282) (.tip 1759)) (.tip 1012))
    (.fork (.tip 2669) (.tip 1286))))) (.fork (.fork (.fork (.fork (.fork (.tip 2729) (.tip 529))
    (.tip 1799)) (.fork (.tip 1820) (.tip 946))) (.fork (.fork (.fork (.tip 1192) (.tip 1995)) (.tip
    724)) (.fork (.tip 1930) (.tip 266)))) (.fork (.fork (.fork (.fork (.tip 1645) (.tip 1893))
    (.tip 373)) (.fork (.tip 648) (.tip 1530))) (.fork (.fork (.fork (.tip 83) (.tip 469)) (.tip
    2497)) (.fork (.tip 1486) (.tip 2617))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 55) (.tip 1767)) (.tip 386)) (.fork (.fork (.tip 584) (.tip 2178)) (.tip 1568))) (.fork
    (.fork (.fork (.tip 2582) (.tip 2528)) (.tip 2030)) (.fork (.tip 2309) (.tip 2041)))) (.fork
    (.fork (.fork (.fork (.tip 120) (.tip 2488)) (.tip 88)) (.fork (.tip 572) (.tip 2143))) (.fork
    (.fork (.fork (.tip 2246) (.tip 776)) (.tip 764)) (.fork (.tip 1967) (.tip 743))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 2626) (.tip 1797)) (.tip 497)) (.fork (.tip 1109) (.tip 943)))
    (.fork (.fork (.fork (.tip 294) (.tip 769)) (.tip 1894)) (.fork (.tip 771) (.tip 133)))) (.fork
    (.fork (.fork (.fork (.tip 2518) (.tip 1435)) (.tip 1166)) (.fork (.tip 636) (.tip 2126)))
    (.fork (.fork (.fork (.tip 420) (.tip 1096)) (.tip 1305)) (.fork (.tip 864) (.tip 2753))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 332) (.tip 1534)) (.tip 990)) (.fork (.tip 2297)
    (.tip 1374))) (.fork (.fork (.fork (.tip 2353) (.tip 2158)) (.tip 2189)) (.fork (.tip 905) (.tip
    2636)))) (.fork (.fork (.fork (.fork (.tip 109) (.tip 1433)) (.tip 1146)) (.fork (.tip 600)
    (.tip 1479))) (.fork (.fork (.fork (.tip 387) (.tip 2079)) (.tip 1511)) (.fork (.tip 2785) (.tip
    1841))))) (.fork (.fork (.fork (.fork (.fork (.tip 1769) (.tip 853)) (.tip 1298)) (.fork (.tip
    513) (.tip 1434))) (.fork (.fork (.fork (.tip 2348) (.tip 461)) (.tip 1907)) (.fork (.tip 2740)
    (.tip 739)))) (.fork (.fork (.fork (.fork (.tip 1570) (.tip 391)) (.tip 1000)) (.fork (.tip 657)
    (.tip 1545))) (.fork (.fork (.fork (.tip 2395) (.tip 2148)) (.tip 1823)) (.fork (.tip 695) (.tip
    623))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 746))
    (.tip 921)) (.fork (.fork (.tip 61) (.tip 1456)) (.tip 2603))) (.fork (.fork (.fork (.tip 234)
    (.tip 1914)) (.tip 1664)) (.fork (.tip 669) (.tip 1241)))) (.fork (.fork (.fork (.fork (.tip
    1717) (.tip 1736)) (.tip 40)) (.fork (.tip 528) (.tip 1443))) (.fork (.fork (.fork (.tip 333)
    (.tip 563)) (.tip 2749)) (.fork (.tip 2705) (.tip 226))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 410) (.tip 1406)) (.tip 1005)) (.fork (.tip 1471) (.tip 1711))) (.fork (.fork (.fork (.tip
    1871) (.tip 1982)) (.tip 2413)) (.fork (.tip 756) (.tip 1325)))) (.fork (.fork (.fork (.fork
    (.tip 416) (.tip 2390)) (.tip 1495)) (.fork (.tip 2354) (.tip 1491))) (.fork (.fork (.fork (.tip
    20) (.tip 1273)) (.tip 2444)) (.fork (.tip 846) (.tip 2509)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 103) (.tip 1773)) (.tip 963)) (.fork (.fork (.tip 281) (.tip 2193)) (.tip
    2573))) (.fork (.fork (.fork (.tip 1358) (.tip 1859)) (.tip 2185)) (.fork (.tip 714) (.tip
    1607)))) (.fork (.fork (.fork (.fork (.tip 138) (.tip 1624)) (.tip 1122)) (.fork (.tip 570)
    (.tip 2665))) (.fork (.fork (.fork (.tip 360) (.tip 2058)) (.tip 320)) (.fork (.tip 1885) (.tip
    380))))) (.fork (.fork (.fork (.fork (.fork (.tip 69) (.tip 388)) (.tip 1047)) (.fork (.tip
    1789) (.tip 1413))) (.fork (.fork (.fork (.tip 303) (.tip 1448)) (.tip 1868)) (.fork (.tip 2036)
    (.tip 1653)))) (.fork (.fork (.fork (.fork (.tip 2762) (.tip 1438)) (.tip 848)) (.fork (.tip
    2404) (.tip 2465))) (.fork (.fork (.fork (.tip 277) (.tip 2002)) (.tip 2687)) (.fork (.tip 904)
    (.tip 2101))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 566) (.tip 1331)) (.tip
    361)) (.fork (.fork (.tip 441) (.tip 959)) (.tip 832))) (.fork (.fork (.fork (.tip 246) (.tip
    250)) (.tip 1481)) (.fork (.tip 1778) (.tip 1572)))) (.fork (.fork (.fork (.fork (.tip 114)
    (.tip 1978)) (.tip 1121)) (.fork (.tip 543) (.tip 1136))) (.fork (.fork (.fork (.tip 345) (.tip
    859)) (.tip 1507)) (.fork (.tip 816) (.tip 221))))) (.fork (.fork (.fork (.fork (.fork (.tip
    2512) (.tip 1043)) (.tip 365)) (.fork (.tip 1697) (.tip 1401))) (.fork (.fork (.fork (.tip 1010)
    (.tip 1150)) (.tip 1224)) (.fork (.tip 765) (.tip 1928)))) (.fork (.fork (.fork (.fork (.tip
    2162) (.tip 1919)) (.tip 1161)) (.fork (.tip 292) (.tip 1509))) (.fork (.fork (.fork (.tip 1282)
    (.tip 2106)) (.tip 2417)) (.fork (.tip 858) (.tip 2695)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 39) (.tip 1067)) (.tip 299)) (.fork (.tip 1469) (.tip 1078))) (.fork (.fork (.fork
    (.tip 2075) (.tip 2732)) (.tip 1964)) (.fork (.tip 735) (.tip 1617)))) (.fork (.fork (.fork
    (.fork (.tip 159) (.tip 541)) (.tip 433)) (.fork (.tip 473) (.tip 617))) (.fork (.fork (.fork
    (.tip 381) (.tip 241)) (.tip 929)) (.fork (.tip 2632) (.tip 578))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 926) (.tip 1546)) (.tip 1071)) (.fork (.tip 1723) (.tip 877))) (.fork (.fork (.fork
    (.tip 2800) (.tip 2007)) (.tip 1245)) (.fork (.tip 786) (.tip 269)))) (.fork (.fork (.fork
    (.fork (.tip 419) (.tip 2588)) (.tip 1957)) (.fork (.tip 2704) (.tip 836))) (.fork (.fork (.fork
    (.tip 1369) (.tip 2696)) (.tip 1904)) (.fork (.tip 1292) (.tip 1752)))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 1862) (.tip 1761)) (.tip 875)) (.fork (.fork (.tip 143)
    (.tip 2172)) (.tip 1412))) (.fork (.fork (.fork (.tip 1360) (.tip 1924)) (.tip 2269)) (.fork
    (.tip 1117) (.tip 841)))) (.fork (.fork (.fork (.fork (.tip 105) (.tip 2209)) (.tip 1110))
    (.fork (.tip 283) (.tip 1880))) (.fork (.fork (.fork (.tip 2218) (.tip 856)) (.tip 1745)) (.fork
    (.tip 810) (.tip 137))))) (.fork (.fork (.fork (.fork (.fork (.tip 54) (.tip 2555)) (.tip 1017))
    (.fork (.tip 2503) (.tip 1392))) (.fork (.fork (.fork (.tip 1388) (.tip 635)) (.tip 2627))
    (.fork (.tip 2324) (.tip 1831)))) (.fork (.fork (.fork (.fork (.tip 1180) (.tip 1866)) (.tip
    370)) (.fork (.tip 624) (.tip 1829))) (.fork (.fork (.fork (.tip 405) (.tip 2097)) (.tip 1058))
    (.fork (.tip 2326) (.tip 2378)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 787) (.tip
    1531)) (.tip 972)) (.fork (.tip 456) (.tip 1365))) (.fork (.fork (.fork (.tip 261) (.tip 1633))
    (.tip 1669)) (.fork (.tip 1379) (.tip 1608)))) (.fork (.fork (.fork (.fork (.tip 898) (.tip
    1688)) (.tip 1804)) (.fork (.tip 582) (.tip 2542))) (.fork (.fork (.fork (.tip 1583) (.tip 463))
    (.tip 1272)) (.fork (.tip 2437) (.tip 1689))))) (.fork (.fork (.fork (.fork (.fork (.tip 1693)
    (.tip 1537)) (.tip 1059)) (.fork (.tip 501) (.tip 262))) (.fork (.fork (.fork (.tip 1637) (.tip
    1265)) (.tip 2711)) (.fork (.tip 598) (.tip 454)))) (.fork (.fork (.fork (.fork (.tip 2651)
    (.tip 1744)) (.tip 2257)) (.fork (.tip 1702) (.tip 1533))) (.fork (.fork (.fork (.tip 658) (.tip
    2345)) (.tip 2272)) (.fork (.tip 882) (.tip 1746))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 21) (.tip 1145)) (.tip 954)) (.fork (.fork (.tip 259) (.tip 2181)) (.tip
    1353))) (.fork (.fork (.fork (.tip 1699) (.tip 551)) (.tip 1129)) (.fork (.tip 702) (.tip
    1584)))) (.fork (.fork (.fork (.fork (.tip 574) (.tip 1821)) (.tip 1119)) (.fork (.tip 1198)
    (.tip 1969))) (.fork (.fork (.fork (.tip 1649) (.tip 2049)) (.tip 545)) (.fork (.tip 2231) (.tip
    1499))))) (.fork (.fork (.fork (.fork (.fork (.tip 1496) (.tip 317)) (.tip 1934)) (.fork (.tip
    1472) (.tip 1600))) (.fork (.fork (.fork (.tip 821) (.tip 772)) (.tip 1892)) (.fork (.tip 1480)
    (.tip 160)))) (.fork (.fork (.fork (.fork (.tip 207) (.tip 1855)) (.tip 2440)) (.fork (.tip 206)
    (.tip 1518))) (.fork (.fork (.fork (.tip 35) (.tip 2779)) (.tip 2356)) (.fork (.tip 870) (.tip
    2452)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1174) (.tip 1996)) (.tip 996)) (.fork
    (.tip 2224) (.tip 1939))) (.fork (.fork (.fork (.tip 2702) (.tip 460)) (.tip 1209)) (.fork (.tip
    682) (.tip 1423)))) (.fork (.fork (.fork (.fork (.tip 174) (.tip 2383)) (.tip 703)) (.fork (.tip
    7) (.tip 1485))) (.fork (.fork (.fork (.tip 4) (.tip 50)) (.tip 2284)) (.fork (.tip 2612) (.tip
    1138))))) (.fork (.fork (.fork (.fork (.fork (.tip 478) (.tip 1621)) (.tip 914)) (.fork (.tip
    519) (.tip 44))) (.fork (.fork (.fork (.tip 719) (.tip 2213)) (.tip 1738)) (.fork (.tip 795)
    (.tip 1665)))) (.fork (.fork (.fork (.fork (.tip 481) (.tip 155)) (.tip 1306)) (.fork (.tip 812)
    (.tip 161))) (.fork (.fork (.fork (.tip 2210) (.tip 1277)) (.tip 2150)) (.fork (.tip 358) (.tip
    271)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 11)
    (.tip 745)) (.tip 918)) (.fork (.fork (.tip 432) (.tip 2160)) (.tip 1338))) (.fork (.fork (.fork
    (.tip 231) (.tip 2690)) (.tip 710)) (.fork (.tip 2084) (.tip 1240)))) (.fork (.fork (.fork
    (.fork (.tip 1861) (.tip 1429)) (.tip 1095)) (.fork (.tip 887) (.tip 1024))) (.fork (.fork
    (.fork (.tip 2456) (.tip 2022)) (.tip 2225)) (.fork (.tip 804) (.tip 1528))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 48) (.tip 2455)) (.tip 1002)) (.fork (.tip 1787) (.tip 1822))) (.fork
    (.fork (.fork (.tip 1870) (.tip 766)) (.tip 2332)) (.fork (.tip 1576) (.tip 1324)))) (.fork
    (.fork (.fork (.fork (.tip 415) (.tip 2389)) (.tip 1492)) (.fork (.tip 2525) (.tip 1488)))
    (.fork (.fork (.fork (.tip 19) (.tip 1763)) (.tip 2443)) (.fork (.tip 2759) (.tip 2371))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 27) (.tip 752)) (.tip 1294)) (.fork (.fork (.tip
    280) (.tip 2190)) (.tip 2572))) (.fork (.fork (.fork (.tip 255) (.tip 1858)) (.tip 2087)) (.fork
    (.tip 711) (.tip 1606)))) (.fork (.fork (.fork (.fork (.tip 121) (.tip 1087)) (.tip 662)) (.fork
    (.tip 567) (.tip 1184))) (.fork (.fork (.fork (.tip 1462) (.tip 1093)) (.tip 1263)) (.fork (.tip
    822) (.tip 1076))))) (.fork (.fork (.fork (.fork (.fork (.tip 2009) (.tip 758)) (.tip 1044))
    (.fork (.tip 647) (.tip 2362))) (.fork (.fork (.fork (.tip 2642) (.tip 323)) (.tip 2699)) (.fork
    (.tip 592) (.tip 95)))) (.fork (.fork (.fork (.fork (.tip 2761) (.tip 1887)) (.tip 706)) (.fork
    (.tip 1945) (.tip 1524))) (.fork (.fork (.fork (.tip 80) (.tip 1558)) (.tip 1317)) (.fork (.tip
    1658) (.tip 1734))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 565) (.tip 1764))
    (.tip 212)) (.fork (.fork (.tip 257) (.tip 557)) (.tip 944))) (.fork (.fork (.fork (.tip 243)
    (.tip 1929)) (.tip 379)) (.fork (.tip 687) (.tip 308)))) (.fork (.fork (.fork (.fork (.tip 2264)
    (.tip 2068)) (.tip 1120)) (.fork (.tip 1394) (.tip 1452))) (.fork (.fork (.fork (.tip 1195)
    (.tip 775)) (.tip 761)) (.fork (.tip 813) (.tip 847))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 60) (.tip 524)) (.tip 911)) (.fork (.tip 480) (.tip 727))) (.fork (.fork (.fork (.tip
    2276) (.tip 1977)) (.tip 2692)) (.fork (.tip 818) (.tip 1912)))) (.fork (.fork (.fork (.fork
    (.tip 2161) (.tip 1918)) (.tip 1591)) (.fork (.tip 630) (.tip 1172))) (.fork (.fork (.fork (.tip
    411) (.tip 1555)) (.tip 2416)) (.fork (.tip 430) (.tip 2483)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 176) (.tip 2105)) (.tip 981)) (.fork (.tip 459) (.tip 1966))) (.fork (.fork
    (.fork (.tip 2566) (.tip 2731)) (.tip 1961)) (.fork (.tip 980) (.tip 2726)))) (.fork (.fork
    (.fork (.fork (.tip 218) (.tip 538)) (.tip 1143)) (.fork (.tip 472) (.tip 620))) (.fork (.fork
    (.fork (.tip 77) (.tip 466)) (.tip 725)) (.fork (.tip 2435) (.tip 1247))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 2414) (.tip 1543)) (.tip 872)) (.fork (.tip 989) (.tip 1428))) (.fork (.fork
    (.fork (.tip 1984) (.tip 956)) (.tip 1242)) (.fork (.tip 2591) (.tip 268)))) (.fork (.fork
    (.fork (.fork (.tip 418) (.tip 2587)) (.tip 1954)) (.fork (.tip 654) (.tip 1539))) (.fork (.fork
    (.fork (.tip 1366) (.tip 2681)) (.tip 1903)) (.fork (.tip 894) (.tip 2423)))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 2263) (.tip 1802)) (.tip 296)) (.fork (.fork
    (.tip 142) (.tip 2169)) (.tip 1411))) (.fork (.fork (.fork (.tip 1063) (.tip 1920)) (.tip 1185))
    (.fork (.tip 678) (.tip 1563)))) (.fork (.fork (.fork (.fork (.tip 102) (.tip 2110)) (.tip
    1107)) (.fork (.tip 590) (.tip 1171))) (.fork (.fork (.fork (.tip 1646) (.tip 1154)) (.tip
    1922)) (.fork (.tip 2738) (.tip 136))))) (.fork (.fork (.fork (.fork (.fork (.tip 179) (.tip
    2552)) (.tip 1014)) (.fork (.tip 1474) (.tip 1520))) (.fork (.fork (.fork (.tip 282) (.tip
    1853)) (.tip 2467)) (.fork (.tip 2323) (.tip 1244)))) (.fork (.fork (.fork (.fork (.tip 901)
    (.tip 2578)) (.tip 367)) (.fork (.tip 197) (.tip 1500))) (.fork (.fork (.fork (.tip 797) (.tip
    2094)) (.tip 245)) (.fork (.tip 849) (.tip 2377)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 106) (.tip 1779)) (.tip 969)) (.fork (.tip 490) (.tip 2675))) (.fork (.fork (.fork (.tip
    2015) (.tip 1447)) (.tip 1006)) (.fork (.tip 1378) (.tip 1322)))) (.fork (.fork (.fork (.fork
    (.tip 1463) (.tip 1687)) (.tip 1128)) (.fork (.tip 983) (.tip 1082))) (.fork (.fork (.fork (.tip
    689) (.tip 1760)) (.tip 1269)) (.fork (.tip 831) (.tip 1993))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 75) (.tip 1048)) (.tip 1559)) (.fork (.tip 1979) (.tip 947))) (.fork (.fork (.fork
    (.tip 1193) (.tip 1998)) (.tip 1897)) (.fork (.tip 595) (.tip 1656)))) (.fork (.fork (.fork
    (.fork (.tip 2650) (.tip 1921)) (.tip 376)) (.fork (.tip 1726) (.tip 1721))) (.fork (.fork
    (.fork (.tip 127) (.tip 2344)) (.tip 2470)) (.fork (.tip 1487) (.tip 1743))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 56) (.tip 1142)) (.tip 951)) (.fork (.fork (.tip 444)
    (.tip 784)) (.tip 1350))) (.fork (.fork (.fork (.tip 249) (.tip 550)) (.tip 1126)) (.fork (.tip
    1148) (.tip 2042)))) (.fork (.fork (.fork (.fork (.tip 123) (.tip 2471)) (.tip 188)) (.fork
    (.tip 575) (.tip 1455))) (.fork (.fork (.fork (.tip 1648) (.tip 2046)) (.tip 2197)) (.fork (.tip
    1598) (.tip 1004))))) (.fork (.fork (.fork (.fork (.fork (.tip 1493) (.tip 316)) (.tip 1933))
    (.fork (.tip 865) (.tip 2453))) (.fork (.fork (.fork (.tip 1214) (.tip 506)) (.tip 1309)) (.fork
    (.tip 2506) (.tip 134)))) (.fork (.fork (.fork (.fork (.tip 2347) (.tip 1436)) (.tip 1167))
    (.fork (.tip 205) (.tip 1515))) (.fork (.fork (.fork (.tip 34) (.tip 1097)) (.tip 1308)) (.fork
    (.tip 211) (.tip 2770)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 45) (.tip 1535))
    (.tip 1556)) (.fork (.tip 462) (.tip 937))) (.fork (.fork (.fork (.tip 2701) (.tip 2159)) (.tip
    2192)) (.fork (.tip 744) (.tip 1626)))) (.fork (.fork (.fork (.fork (.tip 110) (.tip 1627))
    (.tip 1228)) (.fork (.tip 603) (.tip 2024))) (.fork (.fork (.fork (.tip 390) (.tip 49)) (.tip
    1278)) (.fork (.tip 2611) (.tip 1373))))) (.fork (.fork (.fork (.fork (.fork (.tip 87) (.tip
    854)) (.tip 913)) (.fork (.tip 516) (.tip 43))) (.fork (.fork (.fork (.tip 324) (.tip 2013))
    (.tip 1595)) (.fork (.tip 2741) (.tip 740)))) (.fork (.fork (.fork (.fork (.tip 1181) (.tip
    763)) (.tip 1303)) (.fork (.tip 809) (.tip 1548))) (.fork (.fork (.fork (.tip 2300) (.tip 1276))
    (.tip 1712)) (.fork (.tip 903) (.tip 1755))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 2557) (.tip 748)) (.tip 924)) (.fork (.fork (.tip 62) (.tip 1457))
    (.tip 2606))) (.fork (.fork (.fork (.tip 1061) (.tip 2647)) (.tip 1498)) (.fork (.tip 672) (.tip
    476)))) (.fork (.fork (.fork (.fork (.tip 96) (.tip 2797)) (.tip 41)) (.fork (.tip 531) (.tip
    1825))) (.fork (.fork (.fork (.tip 827) (.tip 637)) (.tip 2744)) (.fork (.tip 1288) (.tip
    227))))) (.fork (.fork (.fork (.fork (.fork (.tip 902) (.tip 1592)) (.tip 2134)) (.fork (.tip
    802) (.tip 1386))) (.fork (.fork (.fork (.tip 1901) (.tip 556)) (.tip 2531)) (.fork (.tip 1622)
    (.tip 622)))) (.fork (.fork (.fork (.fork (.tip 577) (.tip 2425)) (.tip 521)) (.fork (.tip 618)
    (.tip 1397))) (.fork (.fork (.fork (.tip 184) (.tip 325)) (.tip 1290)) (.fork (.tip 1889) (.tip
    2374)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 104) (.tip 1259)) (.tip 1222)) (.fork
    (.fork (.tip 450) (.tip 2196)) (.tip 1362))) (.fork (.fork (.fork (.tip 258) (.tip 2638)) (.tip
    1594)) (.fork (.tip 1754) (.tip 1599)))) (.fork (.fork (.fork (.fork (.tip 141) (.tip 1625))
    (.tip 919)) (.fork (.tip 573) (.tip 2666))) (.fork (.fork (.fork (.tip 363) (.tip 2061)) (.tip
    1672)) (.fork (.tip 2668) (.tip 2548))))) (.fork (.fork (.fork (.fork (.fork (.tip 2728) (.tip
    526)) (.tip 1798)) (.fork (.tip 1790) (.tip 874))) (.fork (.fork (.fork (.tip 306) (.tip 1634))
    (.tip 1233)) (.fork (.tip 2144) (.tip 265)))) (.fork (.fork (.fork (.fork (.tip 216) (.tip
    1439)) (.tip 1300)) (.fork (.tip 2405) (.tip 1527))) (.fork (.fork (.fork (.tip 82) (.tip 2003))
    (.tip 2419)) (.fork (.tip 1289) (.tip 2102))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 15) (.tip 1334)) (.tip 948)) (.fork (.fork (.tip 583) (.tip 2494)) (.tip 1565)))
    (.fork (.fork (.fork (.tip 2581) (.tip 253)) (.tip 1191)) (.fork (.tip 693) (.tip 1575))))
    (.fork (.fork (.fork (.fork (.tip 571) (.tip 2608)) (.tip 1116)) (.fork (.tip 546) (.tip 2035)))
    (.fork (.fork (.fork (.tip 484) (.tip 860)) (.tip 505)) (.fork (.tip 820) (.tip 1677))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 2513) (.tip 1190)) (.tip 1886)) (.fork (.tip 1108) (.tip
    940))) (.fork (.fork (.fork (.tip 291) (.tip 2047)) (.tip 2792)) (.fork (.tip 2644) (.tip
    581)))) (.fork (.fork (.fork (.fork (.tip 201) (.tip 2458)) (.tip 1165)) (.fork (.tip 293) (.tip
    1512))) (.fork (.fork (.fork (.tip 1283) (.tip 2109)) (.tip 2656)) (.fork (.tip 861) (.tip
    2752)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 331) (.tip 1788)) (.tip 987)) (.fork
    (.tip 664) (.tip 1079))) (.fork (.fork (.fork (.tip 2222) (.tip 1962)) (.tip 1206)) (.fork (.tip
    738) (.tip 2635)))) (.fork (.fork (.fork (.fork (.tip 162) (.tip 1432)) (.tip 800)) (.fork (.tip
    597) (.tip 1476))) (.fork (.fork (.fork (.tip 384) (.tip 242)) (.tip 1510)) (.fork (.tip 2633)
    (.tip 1698))))) (.fork (.fork (.fork (.fork (.fork (.tip 1768) (.tip 2107)) (.tip 1074)) (.fork
    (.tip 1724) (.tip 730))) (.fork (.fork (.fork (.tip 971) (.tip 2010)) (.tip 1312)) (.fork (.tip
    1385) (.tip 1662)))) (.fork (.fork (.fork (.fork (.tip 970) (.tip 1908)) (.tip 1589)) (.fork
    (.tip 2693) (.tip 311))) (.fork (.fork (.fork (.tip 1571) (.tip 2145)) (.tip 1168)) (.fork (.tip
    694) (.tip 1249)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1718)
    (.tip 1741)) (.tip 936)) (.fork (.fork (.tip 438) (.tip 632)) (.tip 1819))) (.fork (.fork (.fork
    (.tip 2791) (.tip 1925)) (.tip 2530)) (.fork (.tip 1118) (.tip 842)))) (.fork (.fork (.fork
    (.fork (.tip 1772) (.tip 1846)) (.tip 908)) (.fork (.tip 670) (.tip 1027))) (.fork (.fork (.fork
    (.tip 2219) (.tip 1453)) (.tip 1254)) (.fork (.tip 991) (.tip 520))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 568) (.tip 230)) (.tip 1020)) (.fork (.tip 2504) (.tip 1318))) (.fork (.fork
    (.fork (.tip 1363) (.tip 958)) (.tip 1218)) (.fork (.tip 685) (.tip 1834)))) (.fork (.fork
    (.fork (.fork (.tip 195) (.tip 1631)) (.tip 1158)) (.fork (.tip 199) (.tip 1503))) (.fork (.fork
    (.fork (.tip 655) (.tip 640)) (.tip 2564)) (.fork (.tip 2327) (.tip 2380)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 1348) (.tip 1532)) (.tip 1655)) (.fork (.tip 1372) (.tip
    2449))) (.fork (.fork (.fork (.tip 2522) (.tip 1953)) (.tip 1670)) (.fork (.tip 726) (.tip
    2195)))) (.fork (.fork (.fork (.fork (.tip 899) (.tip 1845)) (.tip 1137)) (.fork (.tip 585)
    (.tip 2240))) (.fork (.fork (.fork (.tip 692) (.tip 1270)) (.tip 1310)) (.fork (.tip 2438) (.tip
    2372))))) (.fork (.fork (.fork (.fork (.fork (.tip 81) (.tip 1540)) (.tip 1062)) (.fork (.tip
    504) (.tip 304))) (.fork (.fork (.fork (.tip 315) (.tip 2001)) (.tip 925)) (.fork (.tip 601)
    (.tip 455)))) (.fork (.fork (.fork (.fork (.tip 222) (.tip 1899)) (.tip 712)) (.fork (.tip 1703)
    (.tip 1536))) (.fork (.fork (.fork (.tip 1178) (.tip 2136)) (.tip 2273)) (.fork (.tip 1159)
    (.tip 2750))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 100) (.tip 1770)) (.tip
    1660)) (.fork (.fork (.tip 260) (.tip 2184)) (.tip 1460))) (.fork (.fork (.fork (.tip 1700)
    (.tip 2780)) (.tip 1987)) (.fork (.tip 705) (.tip 1587)))) (.fork (.fork (.fork (.fork (.tip
    129) (.tip 1824)) (.tip 1663)) (.fork (.tip 1199) (.tip 2473))) (.fork (.fork (.fork (.tip 602)
    (.tip 1090)) (.tip 548)) (.fork (.tip 2755) (.tip 2270))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 1667) (.tip 1800)) (.tip 1041)) (.fork (.tip 489) (.tip 1601))) (.fork (.fork (.fork (.tip
    2773) (.tip 773)) (.tip 1952)) (.fork (.tip 1210) (.tip 1650)))) (.fork (.fork (.fork (.fork
    (.tip 334) (.tip 1339)) (.tip 2441)) (.fork (.tip 676) (.tip 1031))) (.fork (.fork (.fork (.tip
    343) (.tip 778)) (.tip 2357)) (.fork (.tip 2018) (.tip 2795)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 1643) (.tip 2575)) (.tip 999)) (.fork (.tip 2764) (.tip 1675))) (.fork
    (.fork (.fork (.tip 270) (.tip 1971)) (.tip 1212)) (.fork (.tip 683) (.tip 1678)))) (.fork
    (.fork (.fork (.fork (.tip 177) (.tip 2384)) (.tip 1466)) (.fork (.tip 8) (.tip 2200))) (.fork
    (.fork (.fork (.tip 5) (.tip 2085)) (.tip 2285)) (.fork (.tip 2758) (.tip 1975))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 2261) (.tip 532)) (.tip 1089)) (.fork (.tip 1651) (.tip
    1440))) (.fork (.fork (.fork (.tip 2767) (.tip 767)) (.tip 1739)) (.fork (.tip 1792) (.tip
    515)))) (.fork (.fork (.fork (.fork (.tip 2365) (.tip 2549)) (.tip 1891)) (.fork (.tip 660)
    (.tip 1551))) (.fork (.fork (.fork (.tip 2074) (.tip 1514)) (.tip 611)) (.fork (.tip 359) (.tip
    272))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 0) (.tip 677)) (.tip 1291)) (.fork (.fork (.tip 37) (.tip 1346)) (.tip 2602))) (.fork
    (.fork (.fork (.tip 2215) (.tip 1911)) (.tip 707)) (.fork (.tip 666) (.tip 2147)))) (.fork
    (.fork (.fork (.fork (.tip 965) (.tip 533)) (.tip 302)) (.fork (.tip 525) (.tip 1727))) (.fork
    (.fork (.fork (.tip 330) (.tip 1343)) (.tip 2194)) (.fork (.tip 801) (.tip 1022))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 409) (.tip 1794)) (.tip 2233)) (.fork (.tip 465) (.tip 2138)))
    (.fork (.fork (.fork (.tip 1777) (.tip 1974)) (.tip 2539)) (.fork (.tip 1949) (.tip 1679))))
    (.fork (.fork (.fork (.fork (.tip 183) (.tip 2387)) (.tip 2330)) (.fork (.tip 2396) (.tip
    1972))) (.fork (.fork (.fork (.tip 14) (.tip 2088)) (.tip 1963)) (.fork (.tip 1216) (.tip
    1976)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 28) (.tip 523)) (.tip 960)) (.fork
    (.fork (.tip 194) (.tip 2187)) (.tip 2708))) (.fork (.fork (.fork (.tip 1775) (.tip 2491)) (.tip
    1200)) (.fork (.tip 1375) (.tip 1593)))) (.fork (.fork (.fork (.fork (.tip 791) (.tip 1169))
    (.tip 788)) (.fork (.tip 356) (.tip 2476))) (.fork (.fork (.fork (.tip 974) (.tip 1091)) (.tip
    1235)) (.fork (.tip 1882) (.tip 2248))))) (.fork (.fork (.fork (.fork (.fork (.tip 66) (.tip
    850)) (.tip 997)) (.fork (.tip 2176) (.tip 2360))) (.fork (.fork (.fork (.tip 300) (.tip 1989))
    (.tip 1227)) (.fork (.tip 1211) (.tip 220)))) (.fork (.fork (.fork (.fork (.tip 2351) (.tip
    1884)) (.tip 2654)) (.fork (.tip 680) (.tip 2735))) (.fork (.fork (.fork (.tip 426) (.tip 2121))
    (.tip 2686)) (.fork (.tip 873) (.tip 2615))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 1100) (.tip 1330)) (.tip 263)) (.fork (.fork (.tip 799) (.tip 638)) (.tip 1015)))
    (.fork (.fork (.fork (.tip 240) (.tip 2623)) (.tip 2333)) (.fork (.tip 1070) (.tip 338))))
    (.fork (.fork (.fork (.fork (.tip 2789) (.tip 1815)) (.tip 917)) (.fork (.tip 540) (.tip 1135)))
    (.fork (.fork (.fork (.tip 1720) (.tip 2037)) (.tip 502)) (.fork (.tip 1579) (.tip 1674)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 1690) (.tip 434)) (.tip 1026)) (.fork (.tip 2569) (.tip
    1398))) (.fork (.fork (.fork (.tip 288) (.tip 1549)) (.tip 1221)) (.fork (.tip 762) (.tip
    1641)))) (.fork (.fork (.fork (.fork (.tip 1354) (.tip 2771)) (.tip 1946)) (.fork (.tip 493)
    (.tip 475))) (.fork (.fork (.fork (.tip 1105) (.tip 2103)) (.tip 1139)) (.fork (.tip 428) (.tip
    1719)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 36) (.tip 1785)) (.tip 995)) (.fork
    (.tip 1468) (.tip 1368))) (.fork (.fork (.fork (.tip 1367) (.tip 1264)) (.tip 605)) (.fork (.tip
    732) (.tip 1611)))) (.fork (.fork (.fork (.fork (.tip 122) (.tip 1848)) (.tip 1162)) (.fork
    (.tip 464) (.tip 1473))) (.fork (.fork (.fork (.tip 375) (.tip 2070)) (.tip 2186)) (.fork (.tip
    823) (.tip 1695))))) (.fork (.fork (.fork (.fork (.fork (.tip 892) (.tip 1541)) (.tip 1065))
    (.fork (.tip 1187) (.tip 1425))) (.fork (.fork (.fork (.tip 2459) (.tip 1756)) (.tip 2092))
    (.fork (.tip 783) (.tip 167)))) (.fork (.fork (.fork (.fork (.tip 2207) (.tip 760)) (.tip 713))
    (.fork (.tip 2080) (.tip 835))) (.fork (.fork (.fork (.tip 1876) (.tip 2139)) (.tip 1940))
    (.fork (.tip 1160) (.tip 1749)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 2599) (.tip 2317)) (.tip 930)) (.fork (.fork (.tip 119) (.tip 781)) (.tip 1316))) (.fork
    (.fork (.fork (.tip 2132) (.tip 544)) (.tip 1231)) (.fork (.tip 1114) (.tip 2597)))) (.fork
    (.fork (.fork (.fork (.tip 99) (.tip 1328)) (.tip 499)) (.fork (.tip 534) (.tip 1826))) (.fork
    (.fork (.fork (.tip 1927) (.tip 2028)) (.tip 2489)) (.fork (.tip 807) (.tip 458))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 51) (.tip 2554)) (.tip 1011)) (.fork (.tip 803) (.tip 1389)))
    (.fork (.fork (.fork (.tip 1874) (.tip 634)) (.tip 1001)) (.fork (.tip 2060) (.tip 1635))))
    (.fork (.fork (.fork (.fork (.tip 653) (.tip 389)) (.tip 1124)) (.fork (.tip 621) (.tip 2039)))
    (.fork (.fork (.fork (.tip 402) (.tip 2119)) (.tip 1408)) (.fork (.tip 2182) (.tip 2375))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 401) (.tip 1336)) (.tip 1585)) (.fork (.fork
    (.tip 488) (.tip 68)) (.tip 2236))) (.fork (.fork (.fork (.tip 2170) (.tip 2663)) (.tip 1597))
    (.fork (.tip 986) (.tip 1602)))) (.fork (.fork (.fork (.fork (.tip 649) (.tip 2177)) (.tip
    1735)) (.fork (.tip 576) (.tip 2239))) (.fork (.fork (.fork (.tip 369) (.tip 2064)) (.tip 1266))
    (.fork (.tip 1390) (.tip 1916))))) (.fork (.fork (.fork (.fork (.fork (.tip 646) (.tip 527))
    (.tip 1056)) (.fork (.tip 893) (.tip 1416))) (.fork (.fork (.fork (.tip 309) (.tip 1553)) (.tip
    1236)) (.fork (.tip 2474) (.tip 223)))) (.fork (.fork (.fork (.fork (.tip 1357) (.tip 1055))
    (.tip 1176)) (.fork (.tip 869) (.tip 307))) (.fork (.fork (.fork (.tip 115) (.tip 1766)) (.tip
    2420)) (.fork (.tip 879) (.tip 2776))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 18) (.tip 1144)) (.tip 1489)) (.fork (.fork (.tip 145) (.tip 2495)) (.tip 1516))) (.fork
    (.fork (.fork (.tip 2461) (.tip 1753)) (.tip 593)) (.fork (.tip 699) (.tip 1578)))) (.fork
    (.fork (.fork (.fork (.tip 274) (.tip 1849)) (.tip 107)) (.fork (.tip 552) (.tip 1420))) (.fork
    (.fork (.fork (.tip 1931) (.tip 559)) (.tip 1442)) (.fork (.tip 2230) (.tip 512))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 2129) (.tip 233)) (.tip 298)) (.fork (.tip 486) (.tip 448)))
    (.fork (.fork (.fork (.tip 932) (.tip 397)) (.tip 1475)) (.fork (.tip 2645) (.tip 1644))))
    (.fork (.fork (.fork (.fork (.tip 1060) (.tip 1875)) (.tip 436)) (.fork (.tip 203) (.tip 1237)))
    (.fork (.fork (.fork (.tip 866) (.tip 2112)) (.tip 2096)) (.fork (.tip 1220) (.tip 1728))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 2560) (.tip 1681)) (.tip 993)) (.fork (.tip
    2428) (.tip 1019))) (.fork (.fork (.fork (.tip 2492) (.tip 1965)) (.tip 2536)) (.fork (.tip 208)
    (.tip 1623)))) (.fork (.fork (.fork (.fork (.tip 168) (.tip 1854)) (.tip 2027)) (.fork (.tip 86)
    (.tip 1482))) (.fork (.fork (.fork (.tip 2) (.tip 287)) (.tip 1816)) (.fork (.tip 2369) (.tip
    2722))))) (.fork (.fork (.fork (.fork (.fork (.tip 2563) (.tip 1809)) (.tip 1080)) (.fork (.tip
    667) (.tip 731))) (.fork (.fork (.fork (.tip 1943) (.tip 2212)) (.tip 928)) (.fork (.tip 792)
    (.tip 844)))) (.fork (.fork (.fork (.fork (.tip 793) (.tip 2786)) (.tip 1838)) (.fork (.tip 811)
    (.tip 839))) (.fork (.fork (.fork (.tip 2111) (.tip 2312)) (.tip 934)) (.fork (.tip 148) (.tip
    172))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 26) (.tip
    889)) (.tip 215)) (.fork (.fork (.tip 187) (.tip 2163)) (.tip 2311))) (.fork (.fork (.fork (.tip
    1186) (.tip 1444)) (.tip 1955)) (.fork (.tip 1730) (.tip 1557)))) (.fork (.fork (.fork (.fork
    (.tip 967) (.tip 2252)) (.tip 1101)) (.fork (.tip 2078) (.tip 1523))) (.fork (.fork (.fork (.tip
    722) (.tip 236)) (.tip 2765)) (.fork (.tip 2630) (.tip 1668))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 128) (.tip 1915)) (.tip 907)) (.fork (.tip 2267) (.tip 2140))) (.fork (.fork (.fork
    (.tip 276) (.tip 238)) (.tip 1936)) (.fork (.tip 1577) (.tip 1612)))) (.fork (.fork (.fork
    (.fork (.tip 1351) (.tip 2593)) (.tip 1951)) (.fork (.tip 64) (.tip 1494))) (.fork (.fork (.fork
    (.tip 31) (.tip 554)) (.tip 1990)) (.fork (.tip 2062) (.tip 1710)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 30) (.tip 1776)) (.tip 698)) (.fork (.fork (.tip 586) (.tip 22))
    (.tip 2477))) (.fork (.fork (.fork (.tip 2011) (.tip 1944)) (.tip 2534)) (.fork (.tip 717) (.tip
    1609)))) (.fork (.fork (.fork (.fork (.tip 895) (.tip 1830)) (.tip 1706)) (.fork (.tip 674)
    (.tip 1464))) (.fork (.fork (.fork (.tip 2281) (.tip 1157)) (.tip 251)) (.fork (.tip 825) (.tip
    1052))))) (.fork (.fork (.fork (.fork (.fork (.tip 1567) (.tip 371)) (.tip 1050)) (.fork (.tip
    495) (.tip 2363))) (.fork (.fork (.fork (.tip 2393) (.tip 1636)) (.tip 2659)) (.fork (.tip 2743)
    (.tip 164)))) (.fork (.fork (.fork (.fork (.tip 2164) (.tip 1890)) (.tip 1666)) (.fork (.tip
    645) (.tip 1909))) (.fork (.fork (.fork (.tip 113) (.tip 2124)) (.tip 1682)) (.fork (.tip 1582)
    (.tip 1737))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 643) (.tip 1039)) (.tip
    945)) (.fork (.fork (.tip 425) (.tip 1268)) (.tip 452))) (.fork (.fork (.fork (.tip 335) (.tip
    1932)) (.tip 2029)) (.fork (.tip 2308) (.tip 950)))) (.fork (.fork (.fork (.fork (.tip 413)
    (.tip 2069)) (.tip 151)) (.fork (.tip 2180) (.tip 1030))) (.fork (.fork (.fork (.tip 1196) (.tip
    2040)) (.tip 1751)) (.fork (.tip 881) (.tip 742))))) (.fork (.fork (.fork (.fork (.fork (.tip
    63) (.tip 665)) (.tip 496)) (.fork (.tip 1709) (.tip 2288))) (.fork (.fork (.fork (.tip 1780)
    (.tip 1980)) (.tip 721)) (.fork (.tip 2714) (.tip 1997)))) (.fork (.fork (.fork (.fork (.tip
    2515) (.tip 1872)) (.tip 1808)) (.fork (.tip 633) (.tip 2243))) (.fork (.fork (.fork (.tip 414)
    (.tip 2000)) (.tip 1302)) (.fork (.tip 431) (.tip 2657)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 404) (.tip 1045)) (.tip 1795)) (.fork (.tip 845) (.tip 1371))) (.fork (.fork (.fork
    (.tip 2524) (.tip 553)) (.tip 2188)) (.fork (.tip 1205) (.tip 2618)))) (.fork (.fork (.fork
    (.fork (.tip 74) (.tip 539)) (.tip 407)) (.fork (.tip 594) (.tip 1603))) (.fork (.fork (.fork
    (.tip 149) (.tip 2073)) (.tip 1256)) (.fork (.tip 840) (.tip 1840))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 1217) (.tip 1544)) (.tip 1297)) (.fork (.tip 507) (.tip 1431))) (.fork
    (.fork (.fork (.tip 1985) (.tip 2051)) (.tip 1034)) (.fork (.tip 2083) (.tip 247)))) (.fork
    (.fork (.fork (.fork (.tip 862) (.tip 1747)) (.tip 1810)) (.fork (.tip 2629) (.tip 883))) (.fork
    (.fork (.fork (.tip 1285) (.tip 2620)) (.tip 1335)) (.fork (.tip 897) (.tip 1505)))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip 1253)) (.tip 91)) (.fork (.fork
    (.tip 190) (.tip 1640)) (.tip 1344))) (.fork (.fork (.fork (.tip 1064) (.tip 1923)) (.tip 1188))
    (.fork (.tip 681) (.tip 1566)))) (.fork (.fork (.fork (.fork (.tip 108) (.tip 1685)) (.tip 364))
    (.fork (.tip 806) (.tip 1417))) (.fork (.fork (.fork (.tip 336) (.tip 1400)) (.tip 1813)) (.fork
    (.tip 2023) (.tip 313))))) (.fork (.fork (.fork (.fork (.fork (.tip 182) (.tip 89)) (.tip 1073))
    (.fork (.tip 471) (.tip 1315))) (.fork (.fork (.fork (.tip 2198) (.tip 503)) (.tip 2671)) (.fork
    (.tip 1381) (.tip 1526)))) (.fork (.fork (.fork (.fork (.tip 1102) (.tip 2579)) (.tip 2410))
    (.fork (.tip 290) (.tip 382))) (.fork (.fork (.fork (.tip 1784) (.tip 1765)) (.tip 1049)) (.fork
    (.tip 2782) (.tip 1716)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 185) (.tip 1042))
    (.tip 975)) (.fork (.tip 491) (.tip 2447))) (.fork (.fork (.fork (.tip 2401) (.tip 2044)) (.tip
    1203)) (.fork (.tip 814) (.tip 341)))) (.fork (.fork (.fork (.fork (.tip 150) (.tip 1842)) (.tip
    1134)) (.fork (.tip 349) (.tip 2338))) (.fork (.fork (.fork (.tip 1913) (.tip 2117)) (.tip 608))
    (.fork (.tip 837) (.tip 1994))))) (.fork (.fork (.fork (.fork (.fork (.tip 78) (.tip 2156))
    (.tip 1226)) (.fork (.tip 2057) (.tip 770))) (.fork (.fork (.fork (.tip 2677) (.tip 1450)) (.tip
    1239)) (.fork (.tip 596) (.tip 625)))) (.fork (.fork (.fork (.fork (.tip 2278) (.tip 2113))
    (.tip 377)) (.fork (.tip 651) (.tip 509))) (.fork (.fork (.fork (.tip 1175) (.tip 2133)) (.tip
    1326)) (.fork (.tip 885) (.tip 2485))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 98) (.tip 628)) (.tip 1399)) (.fork (.fork (.tip 487) (.tip 140)) (.tip 1356))) (.fork
    (.fork (.fork (.tip 1189) (.tip 1938)) (.tip 1127)) (.fork (.tip 2021) (.tip 736)))) (.fork
    (.fork (.fork (.fork (.tip 126) (.tip 2071)) (.tip 701)) (.fork (.tip 558) (.tip 1458))) (.fork
    (.fork (.fork (.tip 351) (.tip 284)) (.tip 1009)) (.fork (.tip 443) (.tip 2108))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 1057) (.tip 754)) (.tip 1038)) (.fork (.tip 2305) (.tip
    1407))) (.fork (.fork (.fork (.tip 1673) (.tip 1983)) (.tip 2122)) (.fork (.tip 2537) (.tip
    46)))) (.fork (.fork (.fork (.fork (.tip 1183) (.tip 1094)) (.tip 1170)) (.fork (.tip 1201)
    (.tip 733))) (.fork (.fork (.fork (.tip 58) (.tip 1274)) (.tip 1311)) (.fork (.tip 688) (.tip
    1843)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1177) (.tip 1418)) (.tip 1403))
    (.fork (.tip 953) (.tip 938))) (.fork (.fork (.fork (.tip 267) (.tip 2716)) (.tip 2090)) (.fork
    (.tip 747) (.tip 1629)))) (.fork (.fork (.fork (.fork (.tip 16) (.tip 1857)) (.tip 1349)) (.fork
    (.tip 609) (.tip 2480))) (.fork (.fork (.fork (.tip 396) (.tip 52)) (.tip 1281)) (.fork (.tip
    2291) (.tip 2723))))) (.fork (.fork (.fork (.fork (.fork (.tip 2558) (.tip 1262)) (.tip 1086))
    (.fork (.tip 884) (.tip 70))) (.fork (.fork (.fork (.tip 482) (.tip 1267)) (.tip 1248)) (.fork
    (.tip 1732) (.tip 517)))) (.fork (.fork (.fork (.fork (.tip 440) (.tip 2290)) (.tip 1304))
    (.fork (.tip 2407) (.tip 2746))) (.fork (.fork (.fork (.tip 2567) (.tip 2154)) (.tip 613))
    (.fork (.tip 909) (.tip 229)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 25) (.tip 1758)) (.tip 214)) (.fork (.fork (.tip 38) (.tip 1016)) (.tip
    2605))) (.fork (.fork (.fork (.tip 2216) (.tip 1441)) (.tip 1003)) (.fork (.tip 1729) (.tip
    1554)))) (.fork (.fork (.fork (.fork (.tip 93) (.tip 2251)) (.tip 1098)) (.fork (.tip 2077)
    (.tip 1522))) (.fork (.fork (.fork (.tip 2710) (.tip 2025)) (.tip 2321)) (.fork (.tip 1213)
    (.tip 1025))))) (.fork (.fork (.fork (.fork (.fork (.tip 1642) (.tip 1877)) (.tip 2234)) (.fork
    (.tip 2266) (.tip 1383))) (.fork (.fork (.fork (.tip 273) (.tip 235)) (.tip 2720)) (.fork (.tip
    753) (.tip 1632)))) (.fork (.fork (.fork (.fork (.tip 186) (.tip 1860)) (.tip 1152)) (.fork
    (.tip 2174) (.tip 1973))) (.fork (.fork (.fork (.tip 399) (.tip 2091)) (.tip 1287)) (.fork (.tip
    1888) (.tip 1355)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 29) (.tip 1258)) (.tip
    697)) (.fork (.fork (.tip 346) (.tip 1562)) (.tip 2674))) (.fork (.fork (.fork (.tip 1867) (.tip
    1941)) (.tip 2533)) (.fork (.tip 1376) (.tip 1596)))) (.fork (.fork (.fork (.fork (.tip 135)
    (.tip 935)) (.tip 1705)) (.fork (.tip 673) (.tip 2398))) (.fork (.fork (.fork (.tip 357) (.tip
    1156)) (.tip 931)) (.fork (.tip 2059) (.tip 1844))))) (.fork (.fork (.fork (.fork (.fork (.tip
    1564) (.tip 368)) (.tip 998)) (.fork (.tip 1477) (.tip 1410))) (.fork (.fork (.fork (.tip 2392)
    (.tip 1992)) (.tip 1230)) (.fork (.tip 1484) (.tip 163)))) (.fork (.fork (.fork (.fork (.tip
    213) (.tip 329)) (.tip 709)) (.fork (.tip 1427) (.tip 2545))) (.fork (.fork (.fork (.tip 112)
    (.tip 326)) (.tip 1320)) (.fork (.tip 876) (.tip 1619))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 12) (.tip 1333)) (.tip 942)) (.fork (.fork (.tip 424) (.tip 328)) (.tip
    449))) (.fork (.fork (.fork (.tip 2168) (.tip 2624)) (.tip 1208)) (.fork (.tip 690) (.tip
    949)))) (.fork (.fork (.fork (.fork (.tip 412) (.tip 2066)) (.tip 829)) (.fork (.tip 2179) (.tip
    2125))) (.fork (.fork (.fork (.tip 342) (.tip 1295)) (.tip 1748)) (.fork (.tip 1580) (.tip
    170))))) (.fork (.fork (.fork (.fork (.fork (.tip 1691) (.tip 704)) (.tip 1029)) (.fork (.tip
    2570) (.tip 2287))) (.fork (.fork (.fork (.tip 992) (.tip 1550)) (.tip 2336)) (.fork (.tip 2713)
    (.tip 1250)))) (.fork (.fork (.fork (.fork (.tip 198) (.tip 1869)) (.tip 1807)) (.fork (.tip
    494) (.tip 2242))) (.fork (.fork (.fork (.tip 1106) (.tip 1999)) (.tip 1299)) (.fork (.tip 855)
    (.tip 1722)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 403) (.tip 2206)) (.tip 984))
    (.fork (.tip 2302) (.tip 1898))) (.fork (.fork (.fork (.tip 1370) (.tip 1959)) (.tip 2719))
    (.fork (.tip 1204) (.tip 1614)))) (.fork (.fork (.fork (.fork (.tip 73) (.tip 536)) (.tip 1163))
    (.fork (.tip 591) (.tip 880))) (.fork (.fork (.fork (.tip 378) (.tip 785)) (.tip 607)) (.fork
    (.tip 2228) (.tip 2203))))) (.fork (.fork (.fork (.fork (.fork (.tip 1937) (.tip 1806)) (.tip
    1068)) (.fork (.tip 979) (.tip 650))) (.fork (.fork (.fork (.tip 321) (.tip 2050)) (.tip 2093))
    (.fork (.tip 1384) (.tip 511)))) (.fork (.fork (.fork (.fork (.tip 228) (.tip 1905)) (.tip 716))
    (.fork (.tip 2081) (.tip 1542))) (.fork (.fork (.fork (.tip 2342) (.tip 2142)) (.tip 1332))
    (.fork (.tip 355) (.tip 2152)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 2600) (.tip 1252)) (.tip 933)) (.fork (.fork (.tip 661) (.tip 782)) (.tip 1341))) (.fork
    (.fork (.fork (.tip 237) (.tip 547)) (.tip 1232)) (.fork (.tip 1115) (.tip 1715)))) (.fork
    (.fork (.fork (.fork (.tip 1771) (.tip 2204)) (.tip 500)) (.fork (.tip 805) (.tip 1414))) (.fork
    (.fork (.fork (.tip 2464) (.tip 2031)) (.tip 1900)) (.fork (.tip 1387) (.tip 1671))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 181) (.tip 2794)) (.tip 1072)) (.fork (.tip 977) (.tip 1132)))
    (.fork (.fork (.fork (.tip 1573) (.tip 1147)) (.tip 2801)) (.fork (.tip 759) (.tip 1525))))
    (.fork (.fork (.fork (.fork (.tip 192) (.tip 1863)) (.tip 1202)) (.fork (.tip 289) (.tip 2146)))
    (.fork (.fork (.fork (.tip 1783) (.tip 2120)) (.tip 851)) (.fork (.tip 2183) (.tip 1713))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 125) (.tip 1337)) (.tip 1586)) (.fork (.tip 453)
    (.tip 2446))) (.fork (.fork (.fork (.tip 2521) (.tip 1950)) (.tip 2798)) (.fork (.tip 723) (.tip
    1605)))) (.fork (.fork (.fork (.fork (.tip 147) (.tip 1839)) (.tip 1131)) (.fork (.tip 579)
    (.tip 616))) (.fork (.fork (.fork (.tip 340) (.tip 2116)) (.tip 1013)) (.fork (.tip 834) (.tip
    1686))))) (.fork (.fork (.fork (.fork (.fork (.tip 1459) (.tip 530)) (.tip 1225)) (.fork (.tip
    2056) (.tip 1419))) (.fork (.fork (.fork (.tip 312) (.tip 2275)) (.tip 1504)) (.fork (.tip 780)
    (.tip 224)))) (.fork (.fork (.fork (.fork (.tip 219) (.tip 1896)) (.tip 374)) (.fork (.tip 352)
    (.tip 508))) (.fork (.fork (.fork (.tip 116) (.tip 2130)) (.tip 2498)) (.fork (.tip 691) (.tip
    2777))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 97) (.tip 1255)) (.tip 1490))
    (.fork (.fork (.tip 146) (.tip 139)) (.tip 1517))) (.fork (.fork (.fork (.tip 2462) (.tip 1935))
    (.tip 1197)) (.fork (.tip 2020) (.tip 1581)))) (.fork (.fork (.fork (.fork (.tip 275) (.tip
    1852)) (.tip 700)) (.fork (.tip 555) (.tip 1421))) (.fork (.fork (.fork (.tip 348) (.tip 560))
    (.tip 1445)) (.fork (.tip 1007) (.tip 1616))))) (.fork (.fork (.fork (.fork (.fork (.tip 2005)
    (.tip 385)) (.tip 1035)) (.fork (.tip 1280) (.tip 451))) (.fork (.fork (.fork (.tip 1508) (.tip
    446)) (.tip 1229)) (.fork (.tip 1207) (.tip 1647)))) (.fork (.fork (.fork (.fork (.tip 204)
    (.tip 1878)) (.tip 439)) (.fork (.tip 639) (.tip 1238))) (.fork (.fork (.fork (.tip 423) (.tip
    2115)) (.tip 2584)) (.fork (.tip 867) (.tip 2585)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 2561) (.tip 1415)) (.tip 1402)) (.fork (.tip 2131) (.tip 1377))) (.fork (.fork (.fork
    (.tip 264) (.tip 1968)) (.tip 2089)) (.fork (.tip 209) (.tip 2486)))) (.fork (.fork (.fork
    (.fork (.tip 171) (.tip 1430)) (.tip 1037)) (.fork (.tip 606) (.tip 2479))) (.fork (.fork (.fork
    (.tip 393) (.tip 2082)) (.tip 1817)) (.fork (.tip 826) (.tip 2149))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 2788) (.tip 1261)) (.tip 1083)) (.fork (.tip 668) (.tip 1437))) (.fork
    (.fork (.fork (.tip 794) (.tip 2016)) (.tip 1502)) (.fork (.tip 988) (.tip 514)))) (.fork (.fork
    (.fork (.fork (.tip 437) (.tip 392)) (.tip 1182)) (.fork (.tip 1111) (.tip 886))) (.fork (.fork
    (.fork (.tip 2173) (.tip 2151)) (.tip 610)) (.fork (.tip 906) (.tip 173))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 2260) (.tip 890)) (.tip 927)) (.fork
    (.fork (.tip 118) (.tip 2166)) (.tip 1133))) (.fork (.fork (.fork (.tip 2429) (.tip 1917)) (.tip
    1958)) (.fork (.tip 675) (.tip 2596)))) (.fork (.fork (.fork (.fork (.tip 968) (.tip 542)) (.tip
    1104)) (.fork (.tip 1832) (.tip 1446))) (.fork (.fork (.fork (.tip 659) (.tip 239)) (.tip 2609))
    (.fork (.tip 1112) (.tip 457))))) (.fork (.fork (.fork (.fork (.fork (.tip 347) (.tip 2551))
    (.tip 1008)) (.fork (.tip 468) (.tip 2141))) (.fork (.fork (.fork (.tip 1873) (.tip 1850)) (.tip
    718)) (.fork (.tip 2434) (.tip 1613)))) (.fork (.fork (.fork (.fork (.tip 652) (.tip 2594))
    (.tip 1123)) (.fork (.tip 65) (.tip 2038))) (.fork (.fork (.fork (.tip 32) (.tip 395)) (.tip
    1293)) (.fork (.tip 1393) (.tip 2510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 400)
    (.tip 1618)) (.tip 966)) (.fork (.fork (.tip 2053) (.tip 23)) (.tip 2399))) (.fork (.fork (.fork
    (.tip 2014) (.tip 2662)) (.tip 1501)) (.fork (.tip 985) (.tip 1610)))) (.fork (.fork (.fork
    (.fork (.tip 896) (.tip 1833)) (.tip 1125)) (.fork (.tip 286) (.tip 1081))) (.fork (.fork (.fork
    (.tip 366) (.tip 857)) (.tip 254)) (.fork (.tip 828) (.tip 1683))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 72) (.tip 1803)) (.tip 1053)) (.fork (.tip 498) (.tip 2048))) (.fork (.fork (.fork
    (.tip 2381) (.tip 1552)) (.tip 2660)) (.fork (.tip 777) (.tip 1426)))) (.fork (.fork (.fork
    (.fork (.tip 2165) (.tip 1054)) (.tip 2054)) (.fork (.tip 868) (.tip 1910))) (.fork (.fork
    (.fork (.tip 429) (.tip 2127)) (.tip 1323)) (.fork (.tip 2099) (.tip 1740))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 644) (.tip 1141)) (.tip 362)) (.fork (.fork (.tip 1465)
    (.tip 2175)) (.tip 1347))) (.fork (.fork (.fork (.tip 2500) (.tip 631)) (.tip 1194)) (.fork
    (.tip 696) (.tip 158)))) (.fork (.fork (.fork (.fork (.tip 117) (.tip 1818)) (.tip 152)) (.fork
    (.tip 549) (.tip 2519))) (.fork (.fork (.fork (.tip 337) (.tip 2043)) (.tip 445)) (.fork (.tip
    2153) (.tip 1837))))) (.fork (.fork (.fork (.fork (.fork (.tip 2128) (.tip 232)) (.tip 1032))
    (.fork (.tip 483) (.tip 1404))) (.fork (.fork (.fork (.tip 1781) (.tip 1151)) (.tip 2501))
    (.fork (.tip 768) (.tip 310)))) (.fork (.fork (.fork (.fork (.tip 2516) (.tip 2249)) (.tip
    1164)) (.fork (.tip 202) (.tip 1714))) (.fork (.fork (.fork (.tip 417) (.tip 961)) (.tip 2095))
    (.fork (.tip 1219) (.tip 1725)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 42) (.tip
    1046)) (.tip 1796)) (.fork (.tip 2366) (.tip 1018))) (.fork (.fork (.fork (.tip 2294) (.tip
    955)) (.tip 2191)) (.fork (.tip 741) (.tip 1620)))) (.fork (.fork (.fork (.fork (.tip 165) (.tip
    1851)) (.tip 2026)) (.fork (.tip 85) (.tip 1604))) (.fork (.fork (.fork (.tip 1) (.tip 2076))
    (.tip 1275)) (.fork (.tip 843) (.tip 1701))))) (.fork (.fork (.fork (.fork (.fork (.tip 84)
    (.tip 1547)) (.tip 1077)) (.fork (.tip 510) (.tip 878))) (.fork (.fork (.fork (.tip 1942) (.tip
    1639)) (.tip 1895)) (.fork (.tip 789) (.tip 248)))) (.fork (.fork (.fork (.fork (.tip 863) (.tip
    1750)) (.tip 922)) (.fork (.tip 808) (.tip 838))) (.fork (.fork (.fork (.tip 2368) (.tip 2621))
    (.tip 1676)) (.fork (.tip 900) (.tip 1313)))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 1099) (.tip 1615)) (.tip 92)) (.fork (.fork (.tip 191) (.tip 833)) (.tip
    728))) (.fork (.fork (.fork (.tip 1361) (.tip 1926)) (.tip 1075)) (.fork (.tip 1069) (.tip
    1569)))) (.fork (.fork (.fork (.fork (.tip 111) (.tip 2318)) (.tip 916)) (.fork (.tip 537) (.tip
    1449))) (.fork (.fork (.fork (.tip 580) (.tip 2034)) (.tip 1814)) (.fork (.tip 2543) (.tip
    314))))) (.fork (.fork (.fork (.fork (.fork (.tip 57) (.tip 131)) (.tip 1023)) (.fork (.tip 474)
    (.tip 1395))) (.fork (.fork (.fork (.tip 285) (.tip 1088)) (.tip 2672)) (.fork (.tip 1382) (.tip
    1638)))) (.fork (.fork (.fork (.fork (.tip 1103) (.tip 1981)) (.tip 2411)) (.fork (.tip 627)
    (.tip 383))) (.fork (.fork (.fork (.tip 408) (.tip 2100)) (.tip 1296)) (.fork (.tip 427) (.tip
    2507)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 278) (.tip 2104)) (.tip 994)) (.fork
    (.tip 920) (.tip 1906))) (.fork (.fork (.fork (.tip 2299) (.tip 2045)) (.tip 604)) (.fork (.tip
    815) (.tip 2171)))) (.fork (.fork (.fork (.fork (.tip 153) (.tip 1478)) (.tip 1805)) (.fork
    (.tip 350) (.tip 619))) (.fork (.fork (.fork (.tip 372) (.tip 2067)) (.tip 1988)) (.fork (.tip
    1391) (.tip 1246))))) (.fork (.fork (.fork (.fork (.fork (.tip 1694) (.tip 1538)) (.tip 1856))
    (.fork (.tip 2431) (.tip 1422))) (.fork (.fork (.fork (.tip 2678) (.tip 1451)) (.tip 2315))
    (.fork (.tip 599) (.tip 166)))) (.fork (.fork (.fork (.fork (.tip 225) (.tip 2114)) (.tip 1179))
    (.fork (.tip 1879) (.tip 157))) (.fork (.fork (.fork (.tip 421) (.tip 2432)) (.tip 1329)) (.fork
    (.tip 888) (.tip 2546))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 24) (.tip
    629)) (.tip 957)) (.fork (.fork (.tip 193) (.tip 470)) (.tip 2707))) (.fork (.fork (.fork (.tip
    1774) (.tip 2293)) (.tip 1130)) (.fork (.tip 708) (.tip 737)))) (.fork (.fork (.fork (.fork
    (.tip 790) (.tip 2072)) (.tip 1801)) (.fork (.tip 561) (.tip 1970))) (.fork (.fork (.fork (.tip
    973) (.tip 2052)) (.tip 1234)) (.fork (.tip 819) (.tip 1680))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 1301) (.tip 757)) (.tip 824)) (.fork (.tip 2306) (.tip 2359))) (.fork (.fork (.fork
    (.tip 297) (.tip 322)) (.tip 2006)) (.fork (.tip 774) (.tip 47)))) (.fork (.fork (.fork (.fork
    (.tip 2350) (.tip 1881)) (.tip 2653)) (.fork (.tip 679) (.tip 2734))) (.fork (.fork (.fork (.tip
    59) (.tip 2118)) (.tip 1314)) (.fork (.tip 1396) (.tip 2614)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 406) (.tip 1791)) (.tip 67)) (.fork (.tip 1529) (.tip 2137))) (.fork (.fork
    (.fork (.tip 2639) (.tip 2717)) (.tip 1215)) (.fork (.tip 1948) (.tip 1424)))) (.fork (.fork
    (.fork (.fork (.tip 17) (.tip 2386)) (.tip 2329)) (.fork (.tip 612) (.tip 2098))) (.fork (.fork
    (.fork (.tip 13) (.tip 53)) (.tip 1960)) (.fork (.tip 2255) (.tip 1704))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 964) (.tip 1812)) (.tip 301)) (.fork (.tip 522) (.tip 71))) (.fork (.fork
    (.fork (.tip 327) (.tip 1342)) (.tip 1251)) (.fork (.tip 798) (.tip 952)))) (.fork (.fork (.fork
    (.fork (.tip 2296) (.tip 2254)) (.tip 1307)) (.fork (.tip 2408) (.tip 2747))) (.fork (.fork
    (.fork (.tip 1865) (.tip 1345)) (.tip 154)) (.fork (.tip 912) (.tip 2155)))))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3666c593262cd74855194393ad4d90])) (.tip
    ([0x3666c593262e574654d54483accd90]))) (.fork (.tip ([0x3666c594662c973554e54483accd90])) (.tip
    ([0x3666c593262cd73954d54483b18d90])))) (.fork (.fork (.tip
    ([0x3666c594662d573254e54483accd90])) (.tip ([0x3666c593262d573354e54463b20d90]))) (.fork (.tip
    ([0x3666c593262d574654cd4483ae4d90])) (.tip ([0x3666c593262cd73554e54483b18d90]))))) (.fork
    (.fork (.fork (.tip ([0x3666c5932632173554e54463accd90])) (.tip
    ([0x3666c593262d573955214463accd90]))) (.fork (.tip ([0x3666c593362d574854e54463ac8d90])) (.tip
    ([0x3666c593262d574854e54333b18d90])))) (.fork (.fork (.tip
    ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c593962c974854d54463accd90]))) (.tip
    ([0x3666c5932632173554e54463accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5933632173554e54463ac8d90])) (.tip ([0x3666c594662c973955214353accd90]))) (.fork (.tip
    ([0x3666c593362d574854e54463ac8d90])) (.tip ([0x3666c593962d574854c94333b18d90])))) (.fork
    (.fork (.tip ([0x3666c5932632173554e54463accd90])) (.tip ([0x3666c593262cd73954d54463b20d90])))
    (.fork (.tip ([0x3666c594662d573954c94483accd90])) (.tip
    ([0x3666c5932632173554e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593262d573955214463accd90])) (.tip ([0x3666c593562c974854cd4463ae4d90]))) (.fork (.tip
    ([0x3666c5933632173954d54323b18d90])) (.tip ([0x3666c593262d574854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c594662d573954c94483accd90])) (.tip ([0x3666c594862d573954c94463accd90])))
    (.tip ([0x3666c5933632173954d54323b18d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593562c973955214463accd90])) (.tip ([0x3666c5932632173554e54333b18d90]))) (.fork (.tip
    ([0x3666c593262d574854cd4393b18d90])) (.tip ([0x3666c593262cd73554e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c594662d573254e54483accd90])) (.tip ([0x3666c594862d573254e54463accd90])))
    (.fork (.tip ([0x3666c593262d574654e54483accd90])) (.tip
    ([0x3666c593262d573954cd4483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593562c973955214463accd90])) (.tip ([0x3666c593262cd73954d54483b18d90]))) (.fork (.tip
    ([0x3666c593262d573955214463accd90])) (.tip ([0x3666c593262e573354d54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262e574854d54463accd90])) (.tip ([0x3666c593262cd73554e54483b18d90])))
    (.tip ([0x3666c5932631973954d54483accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593262d574855194393accd90])) (.tip ([0x3666c593262cd73955214353b18d90]))) (.fork (.tip
    ([0x3666c593362c974854d54463ae4d90])) (.tip ([0x3666c593962d574854c94333b18d90])))) (.fork
    (.fork (.tip ([0x3666c593362c974854e54463ad4d90])) (.tip ([0x3666c593262cd73554e54483b18d90])))
    (.fork (.tip ([0x3666c593362c973955194483ad4d90])) (.tip
    ([0x3666c5932632173954d54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593262cd73954d54483b18d90])) (.tip ([0x3666c5932632173954d54463accd90]))) (.fork (.tip
    ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c593362d573254e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262cd73554e54483b18d90])) (.tip ([0x3666c593262e573354d54483b18d90])))
    (.tip ([0x3666c593262d574854e54463accd90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593262cd74854e54463ad4d90])) (.tip ([0x3666c593362c974854e54353b18d90]))) (.fork (.tip
    ([0x3666c594862e573254d54333b18d90])) (.tip ([0x3666c593362c974654d54483ae4d90])))) (.fork
    (.fork (.tip ([0x3666c594662d574854e54323accd90])) (.tip ([0x3666c593262d574854e54463accd90])))
    (.fork (.tip ([0x3666c593262cd74654d54483ae4d90])) (.tip
    ([0x3666c593262e573354d54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593262d573955214333b18d90])) (.tip ([0x3666c593262cd74854e54353b18d90]))) (.fork (.tip
    ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c593262d573955214333b18d90])))) (.fork
    (.fork (.tip ([0x3666c5932631974854e54353accd90])) (.tip ([0x3666c594862d573954c94333b18d90])))
    (.tip ([0x3666c593262e574854d54333b18d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5932631973554e54483accd90])) (.tip ([0x3666c594862c973954d54463accd90]))) (.fork (.tip
    ([0x3666c593362c974854e54353b18d90])) (.tip ([0x3666c593262d574654cd4483ae4d90])))) (.fork
    (.fork (.tip ([0x3666c593362c973955194483ad4d90])) (.tip ([0x3666c593962d573354c94463b20d90])))
    (.fork (.tip ([0x3666c593562c974654e54483accd90])) (.tip
    ([0x3666c594862e573254d54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593362c973554e54463b20d90])) (.tip ([0x3666c593562c974854e54463accd90]))) (.fork (.tip
    ([0x3666c593562c974854e54463accd90])) (.tip ([0x3666c593362e573254d54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c5932632173954d54463accd90])) (.tip ([0x3666c593362c974854d54393b18d90])))
    (.tip ([0x3666c593262d573955194483accd90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593562c974654e54483accd90])) (.tip ([0x3666c5932631973954d54483accd90]))) (.fork (.tip
    ([0x3666c593562c973954cd4463b20d90])) (.tip ([0x3666c593962c974854d54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c593562c974854e54463accd90])) (.tip ([0x3666c593362c973954d54463b20d90])))
    (.fork (.tip ([0x3666c593262d574654e54483accd90])) (.tip
    ([0x3666c593262d573354e54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593262d574854e54333b18d90])) (.tip ([0x3666c5933632173954d54323b18d90]))) (.fork (.tip
    ([0x3666c593262e574654d54483accd90])) (.tip ([0x3666c593262d573354e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c594662c974854d54393accd90])) (.tip ([0x3666c593262d573954cd4483b18d90])))
    (.tip ([0x3666c5932631973554e54483accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5932632173554e54463accd90])) (.tip ([0x3666c593362c973954d54483b18d90]))) (.fork (.tip
    ([0x3666c593362c974654e54483ad4d90])) (.tip ([0x3666c593262e573354d54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262d573955214333b18d90])) (.tip ([0x3666c593362d574854c94463ae4d90])))
    (.tip ([0x3666c593262d574654e54483accd90])))) (.fork (.fork (.fork (.tip
    ([0x3666c5932631973954d54483accd90])) (.tip ([0x3666c593262cd74854d54463ae4d90]))) (.fork (.tip
    ([0x3666c594662d574854e54323accd90])) (.tip ([0x3666c5932631973954d54483accd90])))) (.fork
    (.fork (.tip ([0x3666c5932632173554e54463accd90])) (.tip ([0x3666c593262cd73954d54463b20d90])))
    (.tip ([0x3666c594862c973554e54463accd90])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3666c5933631974854d54393ac8d90])) (.tip ([0x3666c593262d574854e54463accd90])))
    (.fork (.tip ([0x3666c594662c973554e54483accd90])) (.tip ([0x3666c593962d574854c94463accd90]))))
    (.fork (.fork (.tip ([0x3666c594662e573254d54483accd90])) (.tip
    ([0x3666c593262d573954cd4463b20d90]))) (.fork (.tip ([0x3666c593262d573954cd4483b18d90])) (.tip
    ([0x3666c593262cd73954d54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c5932631974854e54353accd90])) (.tip ([0x3666c593262d574854cd4393b18d90]))) (.fork (.tip
    ([0x3666c593262e574854d54463accd90])) (.tip ([0x3666c5932632173954d54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262cd74854e54353b18d90])) (.tip ([0x3666c594662d573254e54483accd90])))
    (.tip ([0x3666c593262d574854cd4393b18d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593262d573955194483accd90])) (.tip ([0x3666c594662d573954c94483accd90]))) (.fork (.tip
    ([0x3666c593362e574854d54323b18d90])) (.tip ([0x3666c593262cd73954d54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c594862c973554e54463accd90])) (.tip ([0x3666c593262cd73554e54463b20d90])))
    (.fork (.tip ([0x3666c594662c973554e54483accd90])) (.tip
    ([0x3666c5932632173554e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593362d573955214463ac8d90])) (.tip ([0x3666c593562c973954cd4463b20d90]))) (.fork (.tip
    ([0x3666c593262d574854e54333b18d90])) (.tip ([0x3666c593262d573955214333b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262d574654e54483accd90])) (.tip ([0x3666c594862d573254e54463accd90])))
    (.tip ([0x3666c593362d574654e54483ac8d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593262d574854e54333b18d90])) (.tip ([0x3666c5946632173554e54323accd90]))) (.fork (.tip
    ([0x3666c593262cd73554e54483b18d90])) (.tip ([0x3666c593262e574654d54483accd90])))) (.fork
    (.fork (.tip ([0x3666c593262d573354e54463b20d90])) (.tip ([0x3666c594862d573954c94463accd90])))
    (.fork (.tip ([0x3666c593262d573354e54483b18d90])) (.tip
    ([0x3666c593262d573954cd4483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593562c973354e54463b20d90])) (.tip ([0x3666c593362d574854e54323b18d90]))) (.fork (.tip
    ([0x3666c593562c974654e54483accd90])) (.tip ([0x3666c593262e573354d54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593362c974854e54353b18d90])) (.tip ([0x3666c593262cd73554e54483b18d90])))
    (.tip ([0x3666c5932632173954d54463accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5932631974854e54353accd90])) (.tip ([0x3666c593362d573954c94483b18d90]))) (.fork (.tip
    ([0x3666c593262d573954cd4483b18d90])) (.tip ([0x3666c593262d573354e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593362c974654e54483ad4d90])) (.tip ([0x3666c593262cd74854e54463ad4d90])))
    (.tip ([0x3666c594662c973954d54483accd90])))) (.fork (.fork (.fork (.tip
    ([0x3666c594662d574854e54323accd90])) (.tip ([0x3666c593262e574854d54463accd90]))) (.fork (.tip
    ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c593262cd74654d54483ae4d90])))) (.fork
    (.fork (.tip ([0x3666c5932631973954d54483accd90])) (.tip ([0x3666c593262cd74854d54463ae4d90])))
    (.tip ([0x3666c593562c973955214463accd90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593262d573955194483accd90])) (.tip ([0x3666c593362d573955214323b18d90]))) (.fork (.tip
    ([0x3666c593262cd74854d54463ae4d90])) (.tip ([0x3666c593262cd74854e54353b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c593262d573955214463accd90])))
    (.fork (.tip ([0x3666c593262cd73954d54483b18d90])) (.tip
    ([0x3666c593262d573354e54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593262e573354d54483b18d90])) (.tip ([0x3666c593262d573954cd4483b18d90]))) (.fork (.tip
    ([0x3666c593562c974854e54463accd90])) (.tip ([0x3666c5932632173954d54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c594662c973554e54483accd90])) (.tip ([0x3666c593362c974854e54353b18d90])))
    (.tip ([0x3666c5933631974854d54393ac8d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5932631973955214353accd90])) (.tip ([0x3666c593362d574854c94393b18d90]))) (.fork (.tip
    ([0x3666c593362c974854d54463ae4d90])) (.tip ([0x3666c593262d573954cd4483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593362d574854c94393b18d90])) (.tip ([0x3666c593262cd74854d54393b18d90])))
    (.fork (.tip ([0x3666c594662d573254e54483accd90])) (.tip
    ([0x3666c5932632173554e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593362d574854e54323b18d90])) (.tip ([0x3666c593562c973955214463accd90]))) (.fork (.tip
    ([0x3666c593262e574854d54463accd90])) (.tip ([0x3666c593362d573254e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c5932632173954d54463accd90])) (.tip ([0x3666c593262cd73954d54483b18d90])))
    (.tip ([0x3666c5933631973954d54483ac8d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5932631974854e54353accd90])) (.tip ([0x3666c593562c973955194483accd90]))) (.fork (.tip
    ([0x3666c593362c974854e54463ad4d90])) (.tip ([0x3666c593262cd73554e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593562c973955214463accd90])) (.tip ([0x3666c593262cd73954d54463b20d90])))
    (.fork (.tip ([0x3666c593562c974654e54483accd90])) (.tip
    ([0x3666c5932632173954d54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593362d574854e54463ac8d90])) (.tip ([0x3666c593362c973955214353b18d90]))) (.fork (.tip
    ([0x3666c593262d574654e54483accd90])) (.tip ([0x3666c593262d573954cd4483b18d90])))) (.fork
    (.fork (.tip ([0x3666c594662c974854d54393accd90])) (.tip ([0x3666c593962c974854d54463accd90])))
    (.tip ([0x3666c593262d573955194483accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c594662d573955214323accd90])) (.tip ([0x3666c5932632173954d54463accd90]))) (.fork (.tip
    ([0x3666c593562c973354e54483b18d90])) (.tip ([0x3666c593262d574854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262d574855194393accd90])) (.tip ([0x3666c593362c973554e54463b20d90])))
    (.tip ([0x3666c593262d574854e54463accd90])))) (.fork (.fork (.fork (.tip
    ([0x3666c594662c973955214353accd90])) (.tip ([0x3666c593262cd73954d54463b20d90]))) (.fork (.tip
    ([0x3666c594662d574854e54323accd90])) (.tip ([0x3666c5932631973554e54483accd90])))) (.fork
    (.fork (.tip ([0x3666c594662c973954d54483accd90])) (.tip ([0x3666c593362d573954c94463b20d90])))
    (.tip ([0x3666c5932632173954d54463accd90]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3666c5933631973955214353ac8d90])) (.tip
    ([0x3666c593962c974654d54483accd90]))) (.fork (.tip ([0x3666c594662c973554e54483accd90])) (.tip
    ([0x3666c594662d574854c94393accd90])))) (.fork (.fork (.tip
    ([0x3666c594662c973554e54483accd90])) (.tip ([0x3666c593262cd73554e54463b20d90]))) (.fork (.tip
    ([0x3666c593262d574654cd4483ae4d90])) (.tip ([0x3666c593262d573354e54483b18d90]))))) (.fork
    (.fork (.fork (.tip ([0x3666c593262d574854e54463accd90])) (.tip
    ([0x3666c5933632173554e54463ac8d90]))) (.fork (.tip ([0x3666c593262cd74854e54463ad4d90])) (.tip
    ([0x3666c593562c973955214333b18d90])))) (.fork (.fork (.tip
    ([0x3666c593262d573955214463accd90])) (.tip ([0x3666c594662c973554e54483accd90]))) (.tip
    ([0x3666c594862c973554e54463accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5932631973954d54483accd90])) (.tip ([0x3666c594662c973954d54483accd90]))) (.fork (.tip
    ([0x3666c593362c974854e54463ad4d90])) (.tip ([0x3666c593962c974854d54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c594862d573254e54463accd90])) (.tip ([0x3666c593262d573954cd4463b20d90])))
    (.fork (.tip ([0x3666c594662c973554e54483accd90])) (.tip
    ([0x3666c593262d574854e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593262cd73955214463ad4d90])) (.tip ([0x3666c593262d573954cd4463b20d90]))) (.fork (.tip
    ([0x3666c593262cd73954d54483b18d90])) (.tip ([0x3666c593262d574854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c594662c973954d54483accd90])) (.tip ([0x3666c5932632173554e54463accd90])))
    (.tip ([0x3666c5933632173554e54323b18d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593262d574654e54483accd90])) (.tip ([0x3666c5946632173954d54323accd90]))) (.fork (.tip
    ([0x3666c593262d573954cd4483b18d90])) (.tip ([0x3666c593262cd73954d54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262d573354e54463b20d90])) (.tip ([0x3666c594862c973554e54463accd90])))
    (.fork (.tip ([0x3666c593262d573955194483accd90])) (.tip
    ([0x3666c593262cd73954d54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c5932632173954d54463accd90])) (.tip ([0x3666c5933632173554e54323b18d90]))) (.fork (.tip
    ([0x3666c5932632173554e54463accd90])) (.tip ([0x3666c593262e573354d54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593962d574854c94463accd90])) (.tip ([0x3666c593262d573354e54483b18d90])))
    (.tip ([0x3666c5933631973554e54483ac8d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593562c974855194393accd90])) (.tip ([0x3666c593262cd73954d54483b18d90]))) (.fork (.tip
    ([0x3666c593262d574654cd4483ae4d90])) (.tip ([0x3666c593962d573354c94483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593362c973955214463ad4d90])) (.tip ([0x3666c593262cd74854d54463ae4d90])))
    (.tip ([0x3666c593262d574855194393accd90])))) (.fork (.fork (.fork (.tip
    ([0x3666c594662e574854d54323accd90])) (.tip ([0x3666c593262d574854e54463accd90]))) (.fork (.tip
    ([0x3666c593562c974854e54463accd90])) (.tip ([0x3666c593362c973554e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c5932631973954d54483accd90])) (.tip ([0x3666c593262d574854cd4463ae4d90])))
    (.tip ([0x3666c593562c974854e54463accd90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593262cd74654e54483ad4d90])) (.tip ([0x3666c593362d573955214323b18d90]))) (.fork (.tip
    ([0x3666c593262cd73954d54483b18d90])) (.tip ([0x3666c593362c974854d54393b18d90])))) (.fork
    (.fork (.tip ([0x3666c594662d573955214323accd90])) (.tip ([0x3666c593262e574854d54463accd90])))
    (.fork (.tip ([0x3666c593262d574654cd4483ae4d90])) (.tip
    ([0x3666c593962d573354c94483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593262d573354e54483b18d90])) (.tip ([0x3666c593262d573954cd4483b18d90]))) (.fork (.tip
    ([0x3666c593562c974854e54463accd90])) (.tip ([0x3666c5932632173554e54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c5932631973955214353accd90])) (.tip ([0x3666c594862c973554e54333b18d90])))
    (.tip ([0x3666c5932632173954d54333b18d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5932631974854e54353accd90])) (.tip ([0x3666c593362c974854d54393b18d90]))) (.fork (.tip
    ([0x3666c5933632173954d54323b18d90])) (.tip ([0x3666c593262cd74654d54483ae4d90])))) (.fork
    (.fork (.tip ([0x3666c593362c974854d54393b18d90])) (.tip ([0x3666c593262e573354d54463b20d90])))
    (.fork (.tip ([0x3666c594662c973554e54483accd90])) (.tip
    ([0x3666c593262d574854e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593362e573254d54463b20d90])) (.tip ([0x3666c593262d573955214463accd90]))) (.fork (.tip
    ([0x3666c593262d574654e54483accd90])) (.tip ([0x3666c593362c973954d54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262d573955214463accd90])) (.tip ([0x3666c593362d573954c94483b18d90])))
    (.tip ([0x3666c593262cd73955194483ad4d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593262cd74854e54353b18d90])) (.tip ([0x3666c593262d573955194483accd90]))) (.fork (.tip
    ([0x3666c593362d574854e54463ac8d90])) (.tip ([0x3666c593962c974854d54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262d573955214463accd90])) (.tip ([0x3666c593362e573254d54463b20d90])))
    (.fork (.tip ([0x3666c593262d573955194483accd90])) (.tip
    ([0x3666c5932632173954d54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593362d573955214323b18d90])) (.tip ([0x3666c593362d573955214323b18d90]))) (.fork (.tip
    ([0x3666c593262e574654d54483accd90])) (.tip ([0x3666c593262d573354e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c594662d574854c94393accd90])) (.tip ([0x3666c593362c973954d54483b18d90])))
    (.tip ([0x3666c5932631973554e54483accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5932632173954d54463accd90])) (.tip ([0x3666c593262d573955194483accd90]))) (.fork (.tip
    ([0x3666c593262d573354e54483b18d90])) (.tip ([0x3666c593262e574854d54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262e574854d54333b18d90])) (.tip ([0x3666c593362c973954d54463b20d90])))
    (.tip ([0x3666c593562c974654e54483accd90])))) (.fork (.fork (.fork (.tip
    ([0x3666c594662d573955214323accd90])) (.tip ([0x3666c593262d573954cd4463b20d90]))) (.fork (.tip
    ([0x3666c5946632173554e54323accd90])) (.tip ([0x3666c5932631973554e54483accd90])))) (.fork
    (.fork (.tip ([0x3666c594862d573254e54463accd90])) (.tip ([0x3666c593262cd73954d54463b20d90])))
    (.tip ([0x3666c5932632173554e54463accd90])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3666c593262cd74855194393ad4d90])) (.tip ([0x3666c593362d574854e54323b18d90])))
    (.fork (.tip ([0x3666c594662d573254e54483accd90])) (.tip ([0x3666c594862d573254e54463accd90]))))
    (.fork (.fork (.tip ([0x3666c594662d573254e54483accd90])) (.tip
    ([0x3666c593262cd73954d54463b20d90]))) (.fork (.tip ([0x3666c593262d574654e54483accd90])) (.tip
    ([0x3666c593262d573954cd4483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593262d574854e54333b18d90])) (.tip ([0x3666c593562c974854cd4393b18d90]))) (.fork (.tip
    ([0x3666c593962c974854d54463accd90])) (.tip ([0x3666c593262d573955214333b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262cd73955214353b18d90])) (.tip ([0x3666c594662d573954c94483accd90])))
    (.tip ([0x3666c593262d573954cd4483b18d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593262d573955194483accd90])) (.tip ([0x3666c594662c973954d54483accd90]))) (.fork (.tip
    ([0x3666c593362d574854e54323b18d90])) (.tip ([0x3666c593262d573954cd4483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593362c974855194393ad4d90])) (.tip ([0x3666c593262d573354e54463b20d90])))
    (.fork (.tip ([0x3666c593562c974654e54483accd90])) (.tip
    ([0x3666c594862c973954d54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593362d573254e54463b20d90])) (.tip ([0x3666c593262d574854e54463accd90]))) (.fork (.tip
    ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c593262d573955214333b18d90])))) (.fork
    (.fork (.tip ([0x3666c593562c974854e54463accd90])) (.tip ([0x3666c593262d574854cd4393b18d90])))
    (.tip ([0x3666c593362c974654e54483ad4d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593562c974854e54463accd90])) (.tip ([0x3666c593262cd73954d54483b18d90]))) (.fork (.tip
    ([0x3666c593562c974854cd4463ae4d90])) (.tip ([0x3666c593262d574654e54483accd90])))) (.fork
    (.fork (.tip ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c594862c973954d54463accd90])))
    (.fork (.tip ([0x3666c593262d574654e54483accd90])) (.tip
    ([0x3666c593262cd73554e54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593262e573354d54463b20d90])) (.tip ([0x3666c593362c974854e54353b18d90]))) (.fork (.tip
    ([0x3666c593262d574654e54483accd90])) (.tip ([0x3666c593262d573354e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593362c973955214463ad4d90])) (.tip ([0x3666c593262cd73954d54483b18d90])))
    (.tip ([0x3666c5932631974854d54393accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5932631973554e54483accd90])) (.tip ([0x3666c593362c973954d54483b18d90]))) (.fork (.tip
    ([0x3666c593362d574654e54483ac8d90])) (.tip ([0x3666c593262cd73554e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262d574854e54333b18d90])) (.tip ([0x3666c593262cd74854d54463ae4d90])))
    (.tip ([0x3666c5932631973554e54483accd90])))) (.fork (.fork (.fork (.tip
    ([0x3666c594662c974854e54353accd90])) (.tip ([0x3666c593262d574854cd4463ae4d90]))) (.fork (.tip
    ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c593262cd73954d54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c594662c974854e54353accd90])) (.tip ([0x3666c593262d573954cd4463b20d90])))
    (.tip ([0x3666c5932632173554e54463accd90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593562c974855194393accd90])) (.tip ([0x3666c593362c973955214353b18d90]))) (.fork (.tip
    ([0x3666c593262cd73954d54463b20d90])) (.tip ([0x3666c593262cd74854d54393b18d90])))) (.fork
    (.fork (.tip ([0x3666c594662d574854e54323accd90])) (.tip ([0x3666c5932632173954d54463accd90])))
    (.fork (.tip ([0x3666c593262cd73954d54483b18d90])) (.tip
    ([0x3666c593262d573954cd4483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593562c974854e54463accd90])) (.tip ([0x3666c593262cd73554e54483b18d90]))) (.fork (.tip
    ([0x3666c5932632173954d54463accd90])) (.tip ([0x3666c594862c973954d54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c593562c974854e54463accd90])) (.tip ([0x3666c593362c973955214353b18d90])))
    (.tip ([0x3666c5932631973955214353accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5932631974854d54393accd90])) (.tip ([0x3666c593362c974854d54393b18d90]))) (.fork (.tip
    ([0x3666c593362d574854c94463ae4d90])) (.tip ([0x3666c593262cd73954d54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593362c974854d54393b18d90])) (.tip ([0x3666c593262cd73954d54483b18d90])))
    (.fork (.tip ([0x3666c593362c974654e54483ad4d90])) (.tip
    ([0x3666c593262d573955214333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593362d573254e54483b18d90])) (.tip ([0x3666c593262cd73955214463ad4d90]))) (.fork (.tip
    ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c593362c973554e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c5932632173554e54463accd90])) (.tip ([0x3666c593262d573354e54483b18d90])))
    (.tip ([0x3666c593262e574854d54463accd90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c594662c974854e54353accd90]))) (.fork (.tip
    ([0x3666c593362e574854d54463ac8d90])) (.tip ([0x3666c593262e574854d54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c594862d573254e54463accd90])) (.tip ([0x3666c593262d573954cd4463b20d90])))
    (.fork (.tip ([0x3666c593562c974654e54483accd90])) (.tip
    ([0x3666c593262d573955214333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593362c974854e54463ad4d90])) (.tip ([0x3666c593262d574854cd4463ae4d90]))) (.fork (.tip
    ([0x3666c593362d573955214323b18d90])) (.tip ([0x3666c593262d574854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c5932631973954d54483accd90])) (.tip ([0x3666c594862c973954d54463accd90])))
    (.tip ([0x3666c593562c973955194483accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c594662c973955214353accd90])) (.tip ([0x3666c593362d573955214463ac8d90]))) (.fork (.tip
    ([0x3666c593262cd73955194483ad4d90])) (.tip ([0x3666c593562c974854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262d573955194483accd90])) (.tip ([0x3666c594662c974854d54393accd90])))
    (.tip ([0x3666c594862c973954d54463accd90])))) (.fork (.fork (.fork (.tip
    ([0x3666c5946632173554e54323accd90])) (.tip ([0x3666c593262d573354e54463b20d90]))) (.fork (.tip
    ([0x3666c594662c974854e54353accd90])) (.tip ([0x3666c593262e574654d54483accd90])))) (.fork
    (.fork (.tip ([0x3666c594662d573954c94483accd90])) (.tip ([0x3666c593362d574854e54323b18d90])))
    (.tip ([0x3666c594862c973954d54463accd90])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3666c593262cd73955194483ad4d90])) (.tip
    ([0x3666c593262e574654d54483accd90]))) (.fork (.tip ([0x3666c5932631973554e54483accd90])) (.tip
    ([0x3666c593362c973954d54483b18d90])))) (.fork (.fork (.tip
    ([0x3666c5932631973554e54483accd90])) (.tip ([0x3666c593362d573254e54463b20d90]))) (.fork (.tip
    ([0x3666c593562c974654cd4483ae4d90])) (.tip ([0x3666c593362c973554e54483b18d90]))))) (.fork
    (.fork (.fork (.tip ([0x3666c5946632173554e54323accd90])) (.tip
    ([0x3666c593362d573955214463ac8d90]))) (.fork (.tip ([0x3666c593362d574854e54463ac8d90])) (.tip
    ([0x3666c593262d573955214333b18d90])))) (.fork (.fork (.tip
    ([0x3666c593362d574854e54463ac8d90])) (.tip ([0x3666c594662c973954d54483accd90]))) (.tip
    ([0x3666c5932632173554e54463accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5932631974854e54353accd90])) (.tip ([0x3666c5932631973954d54483accd90]))) (.fork (.tip
    ([0x3666c593262cd74854e54463ad4d90])) (.tip ([0x3666c593262e574854d54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c594862c973554e54463accd90])) (.tip ([0x3666c593362c973954d54463b20d90])))
    (.fork (.tip ([0x3666c5932631973554e54483accd90])) (.tip
    ([0x3666c594862c973554e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593362d573955214463ac8d90])) (.tip ([0x3666c593262d573954cd4463b20d90]))) (.fork (.tip
    ([0x3666c5933632173954d54323b18d90])) (.tip ([0x3666c593262d574854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c5932631973954d54483accd90])) (.tip ([0x3666c594862d573254e54463accd90])))
    (.tip ([0x3666c5932632173554e54333b18d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c5933632173554e54323b18d90]))) (.fork (.tip
    ([0x3666c593562c974854cd4393b18d90])) (.tip ([0x3666c593362c973554e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262d573354e54463b20d90])) (.tip ([0x3666c5932632173554e54463accd90])))
    (.fork (.tip ([0x3666c593562c974654e54483accd90])) (.tip
    ([0x3666c593562c973954cd4483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593262e574854d54463accd90])) (.tip ([0x3666c5932632173554e54333b18d90]))) (.fork (.tip
    ([0x3666c593562c973955214463accd90])) (.tip ([0x3666c593962c973354d54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593962c974854d54463accd90])) (.tip ([0x3666c593362c973554e54483b18d90])))
    (.tip ([0x3666c5933631973954d54483ac8d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593262d574855194393accd90])) (.tip ([0x3666c593362c973955214353b18d90]))) (.fork (.tip
    ([0x3666c593262cd74654d54483ae4d90])) (.tip ([0x3666c593262d573354e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262cd73955214463ad4d90])) (.tip ([0x3666c593362c973554e54483b18d90])))
    (.fork (.tip ([0x3666c5932631974854d54393accd90])) (.tip
    ([0x3666c594862c973954d54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593362c973954d54483b18d90])) (.tip ([0x3666c5933632173954d54463ac8d90]))) (.fork (.tip
    ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c593262cd73554e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593362c973554e54483b18d90])) (.tip ([0x3666c593362e573254d54483b18d90])))
    (.tip ([0x3666c593262d574854e54463accd90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593262cd73955214463ad4d90])) (.tip ([0x3666c593362d574854e54323b18d90]))) (.fork (.tip
    ([0x3666c593262cd74854d54393b18d90])) (.tip ([0x3666c593262cd74854d54393b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262d573955214463accd90])) (.tip ([0x3666c593962d574854c94463accd90])))
    (.fork (.tip ([0x3666c593362c974654d54483ae4d90])) (.tip
    ([0x3666c593962c973354d54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593262d573955214333b18d90])) (.tip ([0x3666c593262cd73954d54483b18d90]))) (.fork (.tip
    ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c593562c973955214333b18d90])))) (.fork
    (.fork (.tip ([0x3666c594662c974854e54353accd90])) (.tip ([0x3666c5932632173554e54333b18d90])))
    (.tip ([0x3666c593262e574854d54333b18d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5946632173954d54323accd90])) (.tip ([0x3666c593262cd74854d54393b18d90]))) (.fork (.tip
    ([0x3666c5932632173954d54333b18d90])) (.tip ([0x3666c593362d574654c94483ae4d90])))) (.fork
    (.fork (.tip ([0x3666c593262cd74854d54393b18d90])) (.tip ([0x3666c593962d573354c94463b20d90])))
    (.fork (.tip ([0x3666c5932631973554e54483accd90])) (.tip
    ([0x3666c594862d573254e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593262e573354d54463b20d90])) (.tip ([0x3666c593262d573955214463accd90]))) (.fork (.tip
    ([0x3666c593262d574654e54483accd90])) (.tip ([0x3666c593262cd73954d54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c594862c973954d54463accd90])) (.tip ([0x3666c593262d573954cd4483b18d90])))
    (.tip ([0x3666c593362d573955194483ac8d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593562c973955214333b18d90])) (.tip ([0x3666c5932631973954d54483accd90]))) (.fork (.tip
    ([0x3666c593262cd73954d54463b20d90])) (.tip ([0x3666c593562c974854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262d573955214463accd90])) (.tip ([0x3666c593262e573354d54463b20d90])))
    (.fork (.tip ([0x3666c593962d574654c94483accd90])) (.tip
    ([0x3666c593362d573254e54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593362d574854e54323b18d90])) (.tip ([0x3666c593262d573955214333b18d90]))) (.fork (.tip
    ([0x3666c593262e574654d54483accd90])) (.tip ([0x3666c593562c973354e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262d574855194393accd90])) (.tip ([0x3666c593362d573954c94483b18d90])))
    (.tip ([0x3666c5932631973554e54483accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5932632173554e54463accd90])) (.tip ([0x3666c5933631973954d54483ac8d90]))) (.fork (.tip
    ([0x3666c593362e574654d54483ac8d90])) (.tip ([0x3666c593362e573254d54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262d574854e54333b18d90])) (.tip ([0x3666c593262cd73954d54463b20d90])))
    (.tip ([0x3666c593262d574654e54483accd90])))) (.fork (.fork (.fork (.tip
    ([0x3666c594662c973954d54483accd90])) (.tip ([0x3666c593362c974854d54463ae4d90]))) (.fork (.tip
    ([0x3666c5932632173554e54463accd90])) (.tip ([0x3666c594662c973954d54483accd90])))) (.fork
    (.fork (.tip ([0x3666c594862c973554e54463accd90])) (.tip ([0x3666c593362c973954d54463b20d90])))
    (.tip ([0x3666c5932632173554e54463accd90])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3666c593362d574855194393ac8d90])) (.tip ([0x3666c593362e574854d54323b18d90])))
    (.fork (.tip ([0x3666c593262d574654e54483accd90])) (.tip ([0x3666c594862d573954c94463accd90]))))
    (.fork (.fork (.tip ([0x3666c593262d574654e54483accd90])) (.tip
    ([0x3666c593362d573954c94463b20d90]))) (.fork (.tip ([0x3666c593562c973954cd4483b18d90])) (.tip
    ([0x3666c593362c973954d54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c594662c974854e54353accd90])) (.tip ([0x3666c593262d574854cd4393b18d90]))) (.fork (.tip
    ([0x3666c593262e574854d54463accd90])) (.tip ([0x3666c5932632173954d54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c593362c974854e54353b18d90])) (.tip ([0x3666c594662c973954d54483accd90])))
    (.tip ([0x3666c593262cd73954d54483b18d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593262d573955194483accd90])) (.tip ([0x3666c5932631973954d54483accd90]))) (.fork (.tip
    ([0x3666c593262d574854e54333b18d90])) (.tip ([0x3666c593362c973954d54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262cd74855194393ad4d90])) (.tip ([0x3666c593362c973554e54463b20d90])))
    (.fork (.tip ([0x3666c593262d574654e54483accd90])) (.tip
    ([0x3666c594862c973554e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593262d573354e54463b20d90])) (.tip ([0x3666c593262d574854e54463accd90]))) (.fork (.tip
    ([0x3666c593362d574854e54323b18d90])) (.tip ([0x3666c593262d573955214333b18d90])))) (.fork
    (.fork (.tip ([0x3666c594662d573254e54483accd90])) (.tip ([0x3666c594862d573954c94463accd90])))
    (.tip ([0x3666c593262cd74654e54483ad4d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593362d574654e54483ac8d90])) (.tip ([0x3666c594662e573254d54483accd90]))) (.fork (.tip
    ([0x3666c593262d574854cd4463ae4d90])) (.tip ([0x3666c593962c974654d54483accd90])))) (.fork
    (.fork (.tip ([0x3666c593562c973354e54463b20d90])) (.tip ([0x3666c5932632173954d54463accd90])))
    (.fork (.tip ([0x3666c593562c973354e54483b18d90])) (.tip
    ([0x3666c593362d573954c94483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593262e573354d54463b20d90])) (.tip ([0x3666c593262cd74854e54353b18d90]))) (.fork (.tip
    ([0x3666c593262d574654e54483accd90])) (.tip ([0x3666c593962c973354d54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262cd73955214463ad4d90])) (.tip ([0x3666c593362c973554e54483b18d90])))
    (.tip ([0x3666c5933632173954d54463ac8d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5932631974854e54353accd90])) (.tip ([0x3666c593262cd73954d54483b18d90]))) (.fork (.tip
    ([0x3666c593562c973954cd4483b18d90])) (.tip ([0x3666c593362d573254e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262d574654e54483accd90])) (.tip ([0x3666c593362c974854e54463ad4d90])))
    (.tip ([0x3666c593262d573955194483accd90])))) (.fork (.fork (.fork (.tip
    ([0x3666c5932631974854e54353accd90])) (.tip ([0x3666c593362e574854d54463ac8d90]))) (.fork (.tip
    ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c593362c974654d54483ae4d90])))) (.fork
    (.fork (.tip ([0x3666c594662c973954d54483accd90])) (.tip ([0x3666c593362c974854d54463ae4d90])))
    (.tip ([0x3666c5932632173954d54463accd90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593262d573955214463accd90])) (.tip ([0x3666c593262cd73955214353b18d90]))) (.fork (.tip
    ([0x3666c593262cd74854e54463ad4d90])) (.tip ([0x3666c593362c974854e54353b18d90])))) (.fork
    (.fork (.tip ([0x3666c594662d574854e54323accd90])) (.tip ([0x3666c594862d573954c94463accd90])))
    (.fork (.tip ([0x3666c593362c973954d54483b18d90])) (.tip
    ([0x3666c593562c973354e54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c593562c973954cd4483b18d90]))) (.fork (.tip
    ([0x3666c5932632173954d54463accd90])) (.tip ([0x3666c5932632173954d54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c593262cd73955214353b18d90])))
    (.tip ([0x3666c5933631974854e54353ac8d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5932631974854d54393accd90])) (.tip ([0x3666c593262cd74854d54393b18d90]))) (.fork (.tip
    ([0x3666c593262d574854cd4463ae4d90])) (.tip ([0x3666c593362d573954c94483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262cd74854d54393b18d90])) (.tip ([0x3666c593362c974854d54393b18d90])))
    (.fork (.tip ([0x3666c593262cd74654e54483ad4d90])) (.tip
    ([0x3666c594862c973554e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593362e574854d54323b18d90])) (.tip ([0x3666c593362d573955214463ac8d90]))) (.fork (.tip
    ([0x3666c593962c974854d54463accd90])) (.tip ([0x3666c593262cd73554e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c594862c973954d54463accd90])) (.tip ([0x3666c593362c973954d54483b18d90])))
    (.tip ([0x3666c5933631973554e54483ac8d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5932631973955214353accd90])) (.tip ([0x3666c594662c974854d54393accd90]))) (.fork (.tip
    ([0x3666c593262e574854d54463accd90])) (.tip ([0x3666c593362c973554e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c594862e573254d54463accd90])) (.tip ([0x3666c593362c973954d54463b20d90])))
    (.fork (.tip ([0x3666c593262d574654e54483accd90])) (.tip
    ([0x3666c594862c973954d54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593262cd74854e54463ad4d90])) (.tip ([0x3666c593262d574854cd4463ae4d90]))) (.fork (.tip
    ([0x3666c593262d573955214333b18d90])) (.tip ([0x3666c593262e574854d54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c594662c974854e54353accd90])) (.tip ([0x3666c5932632173954d54463accd90])))
    (.tip ([0x3666c593262d573955194483accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5932631973955214353accd90])) (.tip ([0x3666c5933632173954d54463ac8d90]))) (.fork (.tip
    ([0x3666c593362d573955194483ac8d90])) (.tip ([0x3666c593262d574854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c593362d574855194393ac8d90])) (.tip ([0x3666c5932631974854d54393accd90])))
    (.tip ([0x3666c5932632173954d54463accd90])))) (.fork (.fork (.fork (.tip
    ([0x3666c594662d574854e54323accd90])) (.tip ([0x3666c593362c973954d54463b20d90]))) (.fork (.tip
    ([0x3666c5932631974854e54353accd90])) (.tip ([0x3666c594662c973554e54483accd90])))) (.fork
    (.fork (.tip ([0x3666c593262d573955194483accd90])) (.tip ([0x3666c593262d574854e54333b18d90])))
    (.tip ([0x3666c5932632173954d54463accd90]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3666c5933631974854e54353ac8d90])) (.tip
    ([0x3666c593262e574854d54463accd90]))) (.fork (.tip ([0x3666c5932631973554e54483accd90])) (.tip
    ([0x3666c594662d573954c94483accd90])))) (.fork (.fork (.tip
    ([0x3666c593262e574654d54483accd90])) (.tip ([0x3666c593362c973554e54463b20d90]))) (.fork (.tip
    ([0x3666c593562c974654cd4483ae4d90])) (.tip ([0x3666c593362d573254e54483b18d90]))))) (.fork
    (.fork (.fork (.tip ([0x3666c594662d574854e54323accd90])) (.tip
    ([0x3666c593262cd74854d54393b18d90]))) (.fork (.tip ([0x3666c593362c974854e54463ad4d90])) (.tip
    ([0x3666c5932632173954d54333b18d90])))) (.fork (.fork (.tip
    ([0x3666c593362d573955214463ac8d90])) (.tip ([0x3666c594662c973554e54483accd90]))) (.tip
    ([0x3666c593262cd74854d54393b18d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5932631973954d54483accd90])) (.tip ([0x3666c593262d573955194483accd90]))) (.fork (.tip
    ([0x3666c593262e574854d54333b18d90])) (.tip ([0x3666c593562c974854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c5932632173554e54463accd90])) (.tip ([0x3666c593362d573954c94463b20d90])))
    (.fork (.tip ([0x3666c5932631973554e54483accd90])) (.tip
    ([0x3666c594862d573254e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593362c973955214463ad4d90])) (.tip ([0x3666c593262d573954cd4463b20d90]))) (.fork (.tip
    ([0x3666c593362c973954d54483b18d90])) (.tip ([0x3666c593562c974854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c594662c973554e54483accd90])) (.tip ([0x3666c594862c973554e54463accd90])))
    (.tip ([0x3666c593362e574654d54483ac8d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593262e574654d54483accd90])) (.tip ([0x3666c5946632173554e54323accd90]))) (.fork (.tip
    ([0x3666c593562c973954cd4483b18d90])) (.tip ([0x3666c593362c973954d54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262d573354e54463b20d90])) (.tip ([0x3666c593262d573955214463accd90])))
    (.fork (.tip ([0x3666c593562c973955194483accd90])) (.tip
    ([0x3666c593362c973954d54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593262d573354e54463b20d90])) (.tip ([0x3666c593262d574854e54333b18d90]))) (.fork (.tip
    ([0x3666c593262d574654e54483accd90])) (.tip ([0x3666c593262e573354d54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262cd74854e54353b18d90])) (.tip ([0x3666c593362d573254e54483b18d90])))
    (.tip ([0x3666c593362e574854d54463ac8d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5932631974854e54353accd90])) (.tip ([0x3666c593362c973954d54483b18d90]))) (.fork (.tip
    ([0x3666c593262d573954cd4483b18d90])) (.tip ([0x3666c593362d573954c94483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262cd74654e54483ad4d90])) (.tip ([0x3666c593362c974854d54463ae4d90])))
    (.tip ([0x3666c5932631973954d54483accd90])))) (.fork (.fork (.fork (.tip
    ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c593362d574854e54463ac8d90]))) (.fork (.tip
    ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c593362d573954c94483b18d90])))) (.fork
    (.fork (.tip ([0x3666c594662c973954d54483accd90])) (.tip ([0x3666c593362d574854c94463ae4d90])))
    (.tip ([0x3666c593262d573955214463accd90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593262d574855194393accd90])) (.tip ([0x3666c5933632173954d54323b18d90]))) (.fork (.tip
    ([0x3666c593262cd73554e54483b18d90])) (.tip ([0x3666c593362d574854c94393b18d90])))) (.fork
    (.fork (.tip ([0x3666c594662e574854d54323accd90])) (.tip ([0x3666c593962c974854d54463accd90])))
    (.fork (.tip ([0x3666c593362d574654c94483ae4d90])) (.tip
    ([0x3666c593562c973354e54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593562c973354e54483b18d90])) (.tip ([0x3666c593262d573954cd4483b18d90]))) (.fork (.tip
    ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c5932632173554e54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c594662c973955214353accd90])) (.tip ([0x3666c593262cd74854e54353b18d90])))
    (.tip ([0x3666c5932632173554e54333b18d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5932631974854e54353accd90])) (.tip ([0x3666c593262d574854cd4393b18d90]))) (.fork (.tip
    ([0x3666c593262cd74854d54463ae4d90])) (.tip ([0x3666c593362c974654d54483ae4d90])))) (.fork
    (.fork (.tip ([0x3666c593262d574854cd4393b18d90])) (.tip ([0x3666c593962c973354d54463b20d90])))
    (.fork (.tip ([0x3666c593262d574654e54483accd90])) (.tip
    ([0x3666c594862d573254e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593262d574854e54333b18d90])) (.tip ([0x3666c593262d573955214463accd90]))) (.fork (.tip
    ([0x3666c593262e574854d54463accd90])) (.tip ([0x3666c593262d573354e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c594862d573954c94463accd90])) (.tip ([0x3666c593362c973954d54483b18d90])))
    (.tip ([0x3666c593362c973955194483ad4d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593262cd73955214353b18d90])) (.tip ([0x3666c593262d573955194483accd90]))) (.fork (.tip
    ([0x3666c593262cd74854e54463ad4d90])) (.tip ([0x3666c593962c973354d54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262d573955214463accd90])) (.tip ([0x3666c594862e573254d54463accd90])))
    (.fork (.tip ([0x3666c593562c973955194483accd90])) (.tip
    ([0x3666c594862c973954d54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593362e574854d54323b18d90])) (.tip ([0x3666c593262cd73955214353b18d90]))) (.fork (.tip
    ([0x3666c593962c974654d54483accd90])) (.tip ([0x3666c593262d573354e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c5932631974854d54393accd90])) (.tip ([0x3666c593262e574854d54463accd90])))
    (.tip ([0x3666c5932631973954d54483accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5946632173954d54323accd90])) (.tip ([0x3666c593362d573955194483ac8d90]))) (.fork (.tip
    ([0x3666c593262d573354e54483b18d90])) (.tip ([0x3666c593262d574854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262d573354e54483b18d90])) (.tip ([0x3666c593262cd73554e54463b20d90])))
    (.tip ([0x3666c593262e574854d54463accd90])))) (.fork (.fork (.fork (.tip
    ([0x3666c5932631973955214353accd90])) (.tip ([0x3666c593362d573954c94463b20d90]))) (.fork (.tip
    ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c594662c973554e54483accd90])))) (.fork
    (.fork (.tip ([0x3666c5932631973954d54483accd90])) (.tip ([0x3666c593362c973954d54463b20d90])))
    (.tip ([0x3666c593262d574854e54463accd90])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3666c593362c974855194393ad4d90])) (.tip ([0x3666c593262cd74854e54353b18d90])))
    (.fork (.tip ([0x3666c594862d573254e54333b18d90])) (.tip ([0x3666c593262cd74654d54483ae4d90]))))
    (.fork (.fork (.tip ([0x3666c593262d574854e54463accd90])) (.tip
    ([0x3666c593362c973954d54463b20d90]))) (.fork (.tip ([0x3666c593362d574654e54483ac8d90])) (.tip
    ([0x3666c593362d573954c94483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593562c974854e54333b18d90])) (.tip ([0x3666c593262cd74854e54353b18d90]))) (.fork (.tip
    ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c593262d573955214333b18d90])))) (.fork
    (.fork (.tip ([0x3666c593362c973955214353b18d90])) (.tip ([0x3666c594862c973954d54333b18d90])))
    (.tip ([0x3666c593262cd74854e54353b18d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593562c973955194483accd90])) (.tip ([0x3666c5932632173954d54463accd90]))) (.fork (.tip
    ([0x3666c593262cd74854e54353b18d90])) (.tip ([0x3666c593362d573954c94483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262cd73955194483ad4d90])) (.tip ([0x3666c593362d573254e54463b20d90])))
    (.fork (.tip ([0x3666c593262d574654e54483accd90])) (.tip
    ([0x3666c594862d573954c94333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593262cd73554e54463b20d90])) (.tip ([0x3666c593262d574854e54463accd90]))) (.fork (.tip
    ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c593562c973955214333b18d90])))) (.fork
    (.fork (.tip ([0x3666c593962d574854c94463accd90])) (.tip ([0x3666c593362d574854c94393b18d90])))
    (.tip ([0x3666c5933631973954d54483ac8d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593262d574654e54483accd90])) (.tip ([0x3666c593262cd74854d54463ae4d90]))) (.fork (.tip
    ([0x3666c593262d573954cd4463b20d90])) (.tip ([0x3666c593962d574654c94483accd90])))) (.fork
    (.fork (.tip ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c593262cd73954d54463b20d90])))
    (.fork (.tip ([0x3666c593562c974654e54483accd90])) (.tip
    ([0x3666c593362c973554e54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593962c973354d54463b20d90])) (.tip ([0x3666c5932632173954d54333b18d90]))) (.fork (.tip
    ([0x3666c593562c974654e54483accd90])) (.tip ([0x3666c593262d573354e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c5932631974854d54393accd90])) (.tip ([0x3666c593362c973954d54483b18d90])))
    (.tip ([0x3666c5932631973954d54483accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5932631973554e54483accd90])) (.tip ([0x3666c593362c973554e54483b18d90]))) (.fork (.tip
    ([0x3666c593262cd74654e54483ad4d90])) (.tip ([0x3666c593362c973554e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262e574854d54333b18d90])) (.tip ([0x3666c593362c974854d54463ae4d90])))
    (.tip ([0x3666c5932631973554e54483accd90])))) (.fork (.fork (.fork (.tip
    ([0x3666c5946632173954d54323accd90])) (.tip ([0x3666c593362d574854c94463ae4d90]))) (.fork (.tip
    ([0x3666c593562c974854e54463accd90])) (.tip ([0x3666c593362c973954d54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c594662c973554e54483accd90])) (.tip ([0x3666c593362d573954c94463b20d90])))
    (.tip ([0x3666c5932632173554e54463accd90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593562c973955194483accd90])) (.tip ([0x3666c5933632173554e54323b18d90]))) (.fork (.tip
    ([0x3666c593262cd73554e54463b20d90])) (.tip ([0x3666c593362c974854d54393b18d90])))) (.fork
    (.fork (.tip ([0x3666c594662d573955214323accd90])) (.tip ([0x3666c594862c973954d54463accd90])))
    (.fork (.tip ([0x3666c593362c973954d54483b18d90])) (.tip
    ([0x3666c593562c973954cd4483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593262d573955214463accd90])) (.tip ([0x3666c593262cd73554e54483b18d90]))) (.fork (.tip
    ([0x3666c593262d573955214463accd90])) (.tip ([0x3666c593262e573354d54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c593362c973955214353b18d90])))
    (.tip ([0x3666c5933631973955214353ac8d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593262d574855194393accd90])) (.tip ([0x3666c593362c974854e54353b18d90]))) (.fork (.tip
    ([0x3666c593262cd74854d54463ae4d90])) (.tip ([0x3666c593362c973954d54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c593262cd74854e54463ad4d90])) (.tip ([0x3666c593362c973954d54483b18d90])))
    (.fork (.tip ([0x3666c593262cd73955194483ad4d90])) (.tip
    ([0x3666c594862d573954c94333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593362e573254d54483b18d90])) (.tip ([0x3666c593362c973955214463ad4d90]))) (.fork (.tip
    ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c593262d573354e54483b18d90])))) (.fork
    (.fork (.tip ([0x3666c594862c973554e54463accd90])) (.tip ([0x3666c593362d573254e54483b18d90])))
    (.tip ([0x3666c593262d574854e54463accd90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3666c593362d574854e54463ac8d90])) (.tip ([0x3666c594662c974854e54353accd90]))) (.fork (.tip
    ([0x3666c593262d574854e54463accd90])) (.tip ([0x3666c593962c974854d54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c594862d573254e54463accd90])) (.tip ([0x3666c593362d573954c94463b20d90])))
    (.fork (.tip ([0x3666c593262d573955194483accd90])) (.tip
    ([0x3666c594862d573954c94333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3666c593362e574854d54463ac8d90])) (.tip ([0x3666c593262d574854cd4463ae4d90]))) (.fork (.tip
    ([0x3666c593362d573955214323b18d90])) (.tip ([0x3666c593562c974854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c594662c973954d54483accd90])) (.tip ([0x3666c593262d573955214463accd90])))
    (.tip ([0x3666c5932632173954d54333b18d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3666c5946632173554e54323accd90])) (.tip ([0x3666c5933632173954d54463ac8d90]))) (.fork (.tip
    ([0x3666c593362c973955194483ad4d90])) (.tip ([0x3666c593262d574854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3666c593362d573955194483ac8d90])) (.tip ([0x3666c593262e574854d54463accd90])))
    (.tip ([0x3666c593262d573955214463accd90])))) (.fork (.fork (.fork (.tip
    ([0x3666c593262d574654e54483accd90])) (.tip ([0x3666c593362d573254e54463b20d90]))) (.fork (.tip
    ([0x3666c594662d573254e54483accd90])) (.tip ([0x3666c593962c974654d54483accd90])))) (.fork
    (.fork (.tip ([0x3666c5932631973554e54483accd90])) (.tip ([0x3666c593362d573954c94483b18d90])))
    (.tip ([0x3666c593262d573955214463accd90]))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3166d993262cd74855194393ad4d90])) (.tip
    ([0x3166d993262e574654d54483accd90]))) (.fork (.tip ([0x3166d994662c973554e54483accd90])) (.tip
    ([0x3166d993262cd73954d54483b18d90])))) (.fork (.fork (.tip
    ([0x3166d994662d573254e54483accd90])) (.tip ([0x3166d993262d573354e54463b20d90]))) (.fork (.tip
    ([0x3166d993262d574654cd4483ae4d90])) (.tip ([0x3166d993262cd73554e54483b18d90]))))) (.fork
    (.fork (.fork (.tip ([0x3166d9932632173554e54463accd90])) (.tip
    ([0x3166d993262d573955214463accd90]))) (.fork (.tip ([0x3166d993362d574854e54463ac8d90])) (.tip
    ([0x3166d993262d574854e54333b18d90])))) (.fork (.fork (.tip
    ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d993962c974854d54463accd90]))) (.tip
    ([0x3166d9932632173554e54463accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9933632173554e54463ac8d90])) (.tip ([0x3166d994662c973955214353accd90]))) (.fork (.tip
    ([0x3166d993362d574854e54463ac8d90])) (.tip ([0x3166d993962d574854c94333b18d90])))) (.fork
    (.fork (.tip ([0x3166d9932632173554e54463accd90])) (.tip ([0x3166d993262cd73954d54463b20d90])))
    (.fork (.tip ([0x3166d994662d573954c94483accd90])) (.tip
    ([0x3166d9932632173554e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993262d573955214463accd90])) (.tip ([0x3166d993562c974854cd4463ae4d90]))) (.fork (.tip
    ([0x3166d9933632173954d54323b18d90])) (.tip ([0x3166d993262d574854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d994662d573954c94483accd90])) (.tip ([0x3166d994862d573954c94463accd90])))
    (.tip ([0x3166d9933632173954d54323b18d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993562c973955214463accd90])) (.tip ([0x3166d9932632173554e54333b18d90]))) (.fork (.tip
    ([0x3166d993262d574854cd4393b18d90])) (.tip ([0x3166d993262cd73554e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d994662d573254e54483accd90])) (.tip ([0x3166d994862d573254e54463accd90])))
    (.fork (.tip ([0x3166d993262d574654e54483accd90])) (.tip
    ([0x3166d993262d573954cd4483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993562c973955214463accd90])) (.tip ([0x3166d993262cd73954d54483b18d90]))) (.fork (.tip
    ([0x3166d993262d573955214463accd90])) (.tip ([0x3166d993262e573354d54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262e574854d54463accd90])) (.tip ([0x3166d993262cd73554e54483b18d90])))
    (.tip ([0x3166d9932631973954d54483accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993262d574855194393accd90])) (.tip ([0x3166d993262cd73955214353b18d90]))) (.fork (.tip
    ([0x3166d993362c974854d54463ae4d90])) (.tip ([0x3166d993962d574854c94333b18d90])))) (.fork
    (.fork (.tip ([0x3166d993362c974854e54463ad4d90])) (.tip ([0x3166d993262cd73554e54483b18d90])))
    (.fork (.tip ([0x3166d993362c973955194483ad4d90])) (.tip
    ([0x3166d9932632173954d54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993262cd73954d54483b18d90])) (.tip ([0x3166d9932632173954d54463accd90]))) (.fork (.tip
    ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d993362d573254e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262cd73554e54483b18d90])) (.tip ([0x3166d993262e573354d54483b18d90])))
    (.tip ([0x3166d993262d574854e54463accd90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993262cd74854e54463ad4d90])) (.tip ([0x3166d993362c974854e54353b18d90]))) (.fork (.tip
    ([0x3166d994862e573254d54333b18d90])) (.tip ([0x3166d993362c974654d54483ae4d90])))) (.fork
    (.fork (.tip ([0x3166d994662d574854e54323accd90])) (.tip ([0x3166d993262d574854e54463accd90])))
    (.fork (.tip ([0x3166d993262cd74654d54483ae4d90])) (.tip
    ([0x3166d993262e573354d54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993262d573955214333b18d90])) (.tip ([0x3166d993262cd74854e54353b18d90]))) (.fork (.tip
    ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d993262d573955214333b18d90])))) (.fork
    (.fork (.tip ([0x3166d9932631974854e54353accd90])) (.tip ([0x3166d994862d573954c94333b18d90])))
    (.tip ([0x3166d993262e574854d54333b18d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9932631973554e54483accd90])) (.tip ([0x3166d994862c973954d54463accd90]))) (.fork (.tip
    ([0x3166d993362c974854e54353b18d90])) (.tip ([0x3166d993262d574654cd4483ae4d90])))) (.fork
    (.fork (.tip ([0x3166d993362c973955194483ad4d90])) (.tip ([0x3166d993962d573354c94463b20d90])))
    (.fork (.tip ([0x3166d993562c974654e54483accd90])) (.tip
    ([0x3166d994862e573254d54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993362c973554e54463b20d90])) (.tip ([0x3166d993562c974854e54463accd90]))) (.fork (.tip
    ([0x3166d993562c974854e54463accd90])) (.tip ([0x3166d993362e573254d54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d9932632173954d54463accd90])) (.tip ([0x3166d993362c974854d54393b18d90])))
    (.tip ([0x3166d993262d573955194483accd90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993562c974654e54483accd90])) (.tip ([0x3166d9932631973954d54483accd90]))) (.fork (.tip
    ([0x3166d993562c973954cd4463b20d90])) (.tip ([0x3166d993962c974854d54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d993562c974854e54463accd90])) (.tip ([0x3166d993362c973954d54463b20d90])))
    (.fork (.tip ([0x3166d993262d574654e54483accd90])) (.tip
    ([0x3166d993262d573354e54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993262d574854e54333b18d90])) (.tip ([0x3166d9933632173954d54323b18d90]))) (.fork (.tip
    ([0x3166d993262e574654d54483accd90])) (.tip ([0x3166d993262d573354e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d994662c974854d54393accd90])) (.tip ([0x3166d993262d573954cd4483b18d90])))
    (.tip ([0x3166d9932631973554e54483accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9932632173554e54463accd90])) (.tip ([0x3166d993362c973954d54483b18d90]))) (.fork (.tip
    ([0x3166d993362c974654e54483ad4d90])) (.tip ([0x3166d993262e573354d54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262d573955214333b18d90])) (.tip ([0x3166d993362d574854c94463ae4d90])))
    (.tip ([0x3166d993262d574654e54483accd90])))) (.fork (.fork (.fork (.tip
    ([0x3166d9932631973954d54483accd90])) (.tip ([0x3166d993262cd74854d54463ae4d90]))) (.fork (.tip
    ([0x3166d994662d574854e54323accd90])) (.tip ([0x3166d9932631973954d54483accd90])))) (.fork
    (.fork (.tip ([0x3166d9932632173554e54463accd90])) (.tip ([0x3166d993262cd73954d54463b20d90])))
    (.tip ([0x3166d994862c973554e54463accd90])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3166d9933631974854d54393ac8d90])) (.tip ([0x3166d993262d574854e54463accd90])))
    (.fork (.tip ([0x3166d994662c973554e54483accd90])) (.tip ([0x3166d993962d574854c94463accd90]))))
    (.fork (.fork (.tip ([0x3166d994662e573254d54483accd90])) (.tip
    ([0x3166d993262d573954cd4463b20d90]))) (.fork (.tip ([0x3166d993262d573954cd4483b18d90])) (.tip
    ([0x3166d993262cd73954d54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d9932631974854e54353accd90])) (.tip ([0x3166d993262d574854cd4393b18d90]))) (.fork (.tip
    ([0x3166d993262e574854d54463accd90])) (.tip ([0x3166d9932632173954d54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262cd74854e54353b18d90])) (.tip ([0x3166d994662d573254e54483accd90])))
    (.tip ([0x3166d993262d574854cd4393b18d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993262d573955194483accd90])) (.tip ([0x3166d994662d573954c94483accd90]))) (.fork (.tip
    ([0x3166d993362e574854d54323b18d90])) (.tip ([0x3166d993262cd73954d54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d994862c973554e54463accd90])) (.tip ([0x3166d993262cd73554e54463b20d90])))
    (.fork (.tip ([0x3166d994662c973554e54483accd90])) (.tip
    ([0x3166d9932632173554e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993362d573955214463ac8d90])) (.tip ([0x3166d993562c973954cd4463b20d90]))) (.fork (.tip
    ([0x3166d993262d574854e54333b18d90])) (.tip ([0x3166d993262d573955214333b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262d574654e54483accd90])) (.tip ([0x3166d994862d573254e54463accd90])))
    (.tip ([0x3166d993362d574654e54483ac8d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993262d574854e54333b18d90])) (.tip ([0x3166d9946632173554e54323accd90]))) (.fork (.tip
    ([0x3166d993262cd73554e54483b18d90])) (.tip ([0x3166d993262e574654d54483accd90])))) (.fork
    (.fork (.tip ([0x3166d993262d573354e54463b20d90])) (.tip ([0x3166d994862d573954c94463accd90])))
    (.fork (.tip ([0x3166d993262d573354e54483b18d90])) (.tip
    ([0x3166d993262d573954cd4483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993562c973354e54463b20d90])) (.tip ([0x3166d993362d574854e54323b18d90]))) (.fork (.tip
    ([0x3166d993562c974654e54483accd90])) (.tip ([0x3166d993262e573354d54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993362c974854e54353b18d90])) (.tip ([0x3166d993262cd73554e54483b18d90])))
    (.tip ([0x3166d9932632173954d54463accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9932631974854e54353accd90])) (.tip ([0x3166d993362d573954c94483b18d90]))) (.fork (.tip
    ([0x3166d993262d573954cd4483b18d90])) (.tip ([0x3166d993262d573354e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993362c974654e54483ad4d90])) (.tip ([0x3166d993262cd74854e54463ad4d90])))
    (.tip ([0x3166d994662c973954d54483accd90])))) (.fork (.fork (.fork (.tip
    ([0x3166d994662d574854e54323accd90])) (.tip ([0x3166d993262e574854d54463accd90]))) (.fork (.tip
    ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d993262cd74654d54483ae4d90])))) (.fork
    (.fork (.tip ([0x3166d9932631973954d54483accd90])) (.tip ([0x3166d993262cd74854d54463ae4d90])))
    (.tip ([0x3166d993562c973955214463accd90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993262d573955194483accd90])) (.tip ([0x3166d993362d573955214323b18d90]))) (.fork (.tip
    ([0x3166d993262cd74854d54463ae4d90])) (.tip ([0x3166d993262cd74854e54353b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d993262d573955214463accd90])))
    (.fork (.tip ([0x3166d993262cd73954d54483b18d90])) (.tip
    ([0x3166d993262d573354e54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993262e573354d54483b18d90])) (.tip ([0x3166d993262d573954cd4483b18d90]))) (.fork (.tip
    ([0x3166d993562c974854e54463accd90])) (.tip ([0x3166d9932632173954d54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d994662c973554e54483accd90])) (.tip ([0x3166d993362c974854e54353b18d90])))
    (.tip ([0x3166d9933631974854d54393ac8d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9932631973955214353accd90])) (.tip ([0x3166d993362d574854c94393b18d90]))) (.fork (.tip
    ([0x3166d993362c974854d54463ae4d90])) (.tip ([0x3166d993262d573954cd4483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993362d574854c94393b18d90])) (.tip ([0x3166d993262cd74854d54393b18d90])))
    (.fork (.tip ([0x3166d994662d573254e54483accd90])) (.tip
    ([0x3166d9932632173554e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993362d574854e54323b18d90])) (.tip ([0x3166d993562c973955214463accd90]))) (.fork (.tip
    ([0x3166d993262e574854d54463accd90])) (.tip ([0x3166d993362d573254e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d9932632173954d54463accd90])) (.tip ([0x3166d993262cd73954d54483b18d90])))
    (.tip ([0x3166d9933631973954d54483ac8d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9932631974854e54353accd90])) (.tip ([0x3166d993562c973955194483accd90]))) (.fork (.tip
    ([0x3166d993362c974854e54463ad4d90])) (.tip ([0x3166d993262cd73554e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993562c973955214463accd90])) (.tip ([0x3166d993262cd73954d54463b20d90])))
    (.fork (.tip ([0x3166d993562c974654e54483accd90])) (.tip
    ([0x3166d9932632173954d54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993362d574854e54463ac8d90])) (.tip ([0x3166d993362c973955214353b18d90]))) (.fork (.tip
    ([0x3166d993262d574654e54483accd90])) (.tip ([0x3166d993262d573954cd4483b18d90])))) (.fork
    (.fork (.tip ([0x3166d994662c974854d54393accd90])) (.tip ([0x3166d993962c974854d54463accd90])))
    (.tip ([0x3166d993262d573955194483accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d994662d573955214323accd90])) (.tip ([0x3166d9932632173954d54463accd90]))) (.fork (.tip
    ([0x3166d993562c973354e54483b18d90])) (.tip ([0x3166d993262d574854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262d574855194393accd90])) (.tip ([0x3166d993362c973554e54463b20d90])))
    (.tip ([0x3166d993262d574854e54463accd90])))) (.fork (.fork (.fork (.tip
    ([0x3166d994662c973955214353accd90])) (.tip ([0x3166d993262cd73954d54463b20d90]))) (.fork (.tip
    ([0x3166d994662d574854e54323accd90])) (.tip ([0x3166d9932631973554e54483accd90])))) (.fork
    (.fork (.tip ([0x3166d994662c973954d54483accd90])) (.tip ([0x3166d993362d573954c94463b20d90])))
    (.tip ([0x3166d9932632173954d54463accd90]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3166d9933631973955214353ac8d90])) (.tip
    ([0x3166d993962c974654d54483accd90]))) (.fork (.tip ([0x3166d994662c973554e54483accd90])) (.tip
    ([0x3166d994662d574854c94393accd90])))) (.fork (.fork (.tip
    ([0x3166d994662c973554e54483accd90])) (.tip ([0x3166d993262cd73554e54463b20d90]))) (.fork (.tip
    ([0x3166d993262d574654cd4483ae4d90])) (.tip ([0x3166d993262d573354e54483b18d90]))))) (.fork
    (.fork (.fork (.tip ([0x3166d993262d574854e54463accd90])) (.tip
    ([0x3166d9933632173554e54463ac8d90]))) (.fork (.tip ([0x3166d993262cd74854e54463ad4d90])) (.tip
    ([0x3166d993562c973955214333b18d90])))) (.fork (.fork (.tip
    ([0x3166d993262d573955214463accd90])) (.tip ([0x3166d994662c973554e54483accd90]))) (.tip
    ([0x3166d994862c973554e54463accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9932631973954d54483accd90])) (.tip ([0x3166d994662c973954d54483accd90]))) (.fork (.tip
    ([0x3166d993362c974854e54463ad4d90])) (.tip ([0x3166d993962c974854d54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d994862d573254e54463accd90])) (.tip ([0x3166d993262d573954cd4463b20d90])))
    (.fork (.tip ([0x3166d994662c973554e54483accd90])) (.tip
    ([0x3166d993262d574854e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993262cd73955214463ad4d90])) (.tip ([0x3166d993262d573954cd4463b20d90]))) (.fork (.tip
    ([0x3166d993262cd73954d54483b18d90])) (.tip ([0x3166d993262d574854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d994662c973954d54483accd90])) (.tip ([0x3166d9932632173554e54463accd90])))
    (.tip ([0x3166d9933632173554e54323b18d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993262d574654e54483accd90])) (.tip ([0x3166d9946632173954d54323accd90]))) (.fork (.tip
    ([0x3166d993262d573954cd4483b18d90])) (.tip ([0x3166d993262cd73954d54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262d573354e54463b20d90])) (.tip ([0x3166d994862c973554e54463accd90])))
    (.fork (.tip ([0x3166d993262d573955194483accd90])) (.tip
    ([0x3166d993262cd73954d54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d9932632173954d54463accd90])) (.tip ([0x3166d9933632173554e54323b18d90]))) (.fork (.tip
    ([0x3166d9932632173554e54463accd90])) (.tip ([0x3166d993262e573354d54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993962d574854c94463accd90])) (.tip ([0x3166d993262d573354e54483b18d90])))
    (.tip ([0x3166d9933631973554e54483ac8d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993562c974855194393accd90])) (.tip ([0x3166d993262cd73954d54483b18d90]))) (.fork (.tip
    ([0x3166d993262d574654cd4483ae4d90])) (.tip ([0x3166d993962d573354c94483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993362c973955214463ad4d90])) (.tip ([0x3166d993262cd74854d54463ae4d90])))
    (.tip ([0x3166d993262d574855194393accd90])))) (.fork (.fork (.fork (.tip
    ([0x3166d994662e574854d54323accd90])) (.tip ([0x3166d993262d574854e54463accd90]))) (.fork (.tip
    ([0x3166d993562c974854e54463accd90])) (.tip ([0x3166d993362c973554e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d9932631973954d54483accd90])) (.tip ([0x3166d993262d574854cd4463ae4d90])))
    (.tip ([0x3166d993562c974854e54463accd90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993262cd74654e54483ad4d90])) (.tip ([0x3166d993362d573955214323b18d90]))) (.fork (.tip
    ([0x3166d993262cd73954d54483b18d90])) (.tip ([0x3166d993362c974854d54393b18d90])))) (.fork
    (.fork (.tip ([0x3166d994662d573955214323accd90])) (.tip ([0x3166d993262e574854d54463accd90])))
    (.fork (.tip ([0x3166d993262d574654cd4483ae4d90])) (.tip
    ([0x3166d993962d573354c94483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993262d573354e54483b18d90])) (.tip ([0x3166d993262d573954cd4483b18d90]))) (.fork (.tip
    ([0x3166d993562c974854e54463accd90])) (.tip ([0x3166d9932632173554e54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d9932631973955214353accd90])) (.tip ([0x3166d994862c973554e54333b18d90])))
    (.tip ([0x3166d9932632173954d54333b18d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9932631974854e54353accd90])) (.tip ([0x3166d993362c974854d54393b18d90]))) (.fork (.tip
    ([0x3166d9933632173954d54323b18d90])) (.tip ([0x3166d993262cd74654d54483ae4d90])))) (.fork
    (.fork (.tip ([0x3166d993362c974854d54393b18d90])) (.tip ([0x3166d993262e573354d54463b20d90])))
    (.fork (.tip ([0x3166d994662c973554e54483accd90])) (.tip
    ([0x3166d993262d574854e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993362e573254d54463b20d90])) (.tip ([0x3166d993262d573955214463accd90]))) (.fork (.tip
    ([0x3166d993262d574654e54483accd90])) (.tip ([0x3166d993362c973954d54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262d573955214463accd90])) (.tip ([0x3166d993362d573954c94483b18d90])))
    (.tip ([0x3166d993262cd73955194483ad4d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993262cd74854e54353b18d90])) (.tip ([0x3166d993262d573955194483accd90]))) (.fork (.tip
    ([0x3166d993362d574854e54463ac8d90])) (.tip ([0x3166d993962c974854d54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262d573955214463accd90])) (.tip ([0x3166d993362e573254d54463b20d90])))
    (.fork (.tip ([0x3166d993262d573955194483accd90])) (.tip
    ([0x3166d9932632173954d54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993362d573955214323b18d90])) (.tip ([0x3166d993362d573955214323b18d90]))) (.fork (.tip
    ([0x3166d993262e574654d54483accd90])) (.tip ([0x3166d993262d573354e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d994662d574854c94393accd90])) (.tip ([0x3166d993362c973954d54483b18d90])))
    (.tip ([0x3166d9932631973554e54483accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9932632173954d54463accd90])) (.tip ([0x3166d993262d573955194483accd90]))) (.fork (.tip
    ([0x3166d993262d573354e54483b18d90])) (.tip ([0x3166d993262e574854d54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262e574854d54333b18d90])) (.tip ([0x3166d993362c973954d54463b20d90])))
    (.tip ([0x3166d993562c974654e54483accd90])))) (.fork (.fork (.fork (.tip
    ([0x3166d994662d573955214323accd90])) (.tip ([0x3166d993262d573954cd4463b20d90]))) (.fork (.tip
    ([0x3166d9946632173554e54323accd90])) (.tip ([0x3166d9932631973554e54483accd90])))) (.fork
    (.fork (.tip ([0x3166d994862d573254e54463accd90])) (.tip ([0x3166d993262cd73954d54463b20d90])))
    (.tip ([0x3166d9932632173554e54463accd90])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3166d993262cd74855194393ad4d90])) (.tip ([0x3166d993362d574854e54323b18d90])))
    (.fork (.tip ([0x3166d994662d573254e54483accd90])) (.tip ([0x3166d994862d573254e54463accd90]))))
    (.fork (.fork (.tip ([0x3166d994662d573254e54483accd90])) (.tip
    ([0x3166d993262cd73954d54463b20d90]))) (.fork (.tip ([0x3166d993262d574654e54483accd90])) (.tip
    ([0x3166d993262d573954cd4483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993262d574854e54333b18d90])) (.tip ([0x3166d993562c974854cd4393b18d90]))) (.fork (.tip
    ([0x3166d993962c974854d54463accd90])) (.tip ([0x3166d993262d573955214333b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262cd73955214353b18d90])) (.tip ([0x3166d994662d573954c94483accd90])))
    (.tip ([0x3166d993262d573954cd4483b18d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993262d573955194483accd90])) (.tip ([0x3166d994662c973954d54483accd90]))) (.fork (.tip
    ([0x3166d993362d574854e54323b18d90])) (.tip ([0x3166d993262d573954cd4483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993362c974855194393ad4d90])) (.tip ([0x3166d993262d573354e54463b20d90])))
    (.fork (.tip ([0x3166d993562c974654e54483accd90])) (.tip
    ([0x3166d994862c973954d54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993362d573254e54463b20d90])) (.tip ([0x3166d993262d574854e54463accd90]))) (.fork (.tip
    ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d993262d573955214333b18d90])))) (.fork
    (.fork (.tip ([0x3166d993562c974854e54463accd90])) (.tip ([0x3166d993262d574854cd4393b18d90])))
    (.tip ([0x3166d993362c974654e54483ad4d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993562c974854e54463accd90])) (.tip ([0x3166d993262cd73954d54483b18d90]))) (.fork (.tip
    ([0x3166d993562c974854cd4463ae4d90])) (.tip ([0x3166d993262d574654e54483accd90])))) (.fork
    (.fork (.tip ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d994862c973954d54463accd90])))
    (.fork (.tip ([0x3166d993262d574654e54483accd90])) (.tip
    ([0x3166d993262cd73554e54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993262e573354d54463b20d90])) (.tip ([0x3166d993362c974854e54353b18d90]))) (.fork (.tip
    ([0x3166d993262d574654e54483accd90])) (.tip ([0x3166d993262d573354e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993362c973955214463ad4d90])) (.tip ([0x3166d993262cd73954d54483b18d90])))
    (.tip ([0x3166d9932631974854d54393accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9932631973554e54483accd90])) (.tip ([0x3166d993362c973954d54483b18d90]))) (.fork (.tip
    ([0x3166d993362d574654e54483ac8d90])) (.tip ([0x3166d993262cd73554e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262d574854e54333b18d90])) (.tip ([0x3166d993262cd74854d54463ae4d90])))
    (.tip ([0x3166d9932631973554e54483accd90])))) (.fork (.fork (.fork (.tip
    ([0x3166d994662c974854e54353accd90])) (.tip ([0x3166d993262d574854cd4463ae4d90]))) (.fork (.tip
    ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d993262cd73954d54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d994662c974854e54353accd90])) (.tip ([0x3166d993262d573954cd4463b20d90])))
    (.tip ([0x3166d9932632173554e54463accd90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993562c974855194393accd90])) (.tip ([0x3166d993362c973955214353b18d90]))) (.fork (.tip
    ([0x3166d993262cd73954d54463b20d90])) (.tip ([0x3166d993262cd74854d54393b18d90])))) (.fork
    (.fork (.tip ([0x3166d994662d574854e54323accd90])) (.tip ([0x3166d9932632173954d54463accd90])))
    (.fork (.tip ([0x3166d993262cd73954d54483b18d90])) (.tip
    ([0x3166d993262d573954cd4483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993562c974854e54463accd90])) (.tip ([0x3166d993262cd73554e54483b18d90]))) (.fork (.tip
    ([0x3166d9932632173954d54463accd90])) (.tip ([0x3166d994862c973954d54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d993562c974854e54463accd90])) (.tip ([0x3166d993362c973955214353b18d90])))
    (.tip ([0x3166d9932631973955214353accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9932631974854d54393accd90])) (.tip ([0x3166d993362c974854d54393b18d90]))) (.fork (.tip
    ([0x3166d993362d574854c94463ae4d90])) (.tip ([0x3166d993262cd73954d54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993362c974854d54393b18d90])) (.tip ([0x3166d993262cd73954d54483b18d90])))
    (.fork (.tip ([0x3166d993362c974654e54483ad4d90])) (.tip
    ([0x3166d993262d573955214333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993362d573254e54483b18d90])) (.tip ([0x3166d993262cd73955214463ad4d90]))) (.fork (.tip
    ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d993362c973554e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d9932632173554e54463accd90])) (.tip ([0x3166d993262d573354e54483b18d90])))
    (.tip ([0x3166d993262e574854d54463accd90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d994662c974854e54353accd90]))) (.fork (.tip
    ([0x3166d993362e574854d54463ac8d90])) (.tip ([0x3166d993262e574854d54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d994862d573254e54463accd90])) (.tip ([0x3166d993262d573954cd4463b20d90])))
    (.fork (.tip ([0x3166d993562c974654e54483accd90])) (.tip
    ([0x3166d993262d573955214333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993362c974854e54463ad4d90])) (.tip ([0x3166d993262d574854cd4463ae4d90]))) (.fork (.tip
    ([0x3166d993362d573955214323b18d90])) (.tip ([0x3166d993262d574854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d9932631973954d54483accd90])) (.tip ([0x3166d994862c973954d54463accd90])))
    (.tip ([0x3166d993562c973955194483accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d994662c973955214353accd90])) (.tip ([0x3166d993362d573955214463ac8d90]))) (.fork (.tip
    ([0x3166d993262cd73955194483ad4d90])) (.tip ([0x3166d993562c974854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262d573955194483accd90])) (.tip ([0x3166d994662c974854d54393accd90])))
    (.tip ([0x3166d994862c973954d54463accd90])))) (.fork (.fork (.fork (.tip
    ([0x3166d9946632173554e54323accd90])) (.tip ([0x3166d993262d573354e54463b20d90]))) (.fork (.tip
    ([0x3166d994662c974854e54353accd90])) (.tip ([0x3166d993262e574654d54483accd90])))) (.fork
    (.fork (.tip ([0x3166d994662d573954c94483accd90])) (.tip ([0x3166d993362d574854e54323b18d90])))
    (.tip ([0x3166d994862c973954d54463accd90])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3166d993262cd73955194483ad4d90])) (.tip
    ([0x3166d993262e574654d54483accd90]))) (.fork (.tip ([0x3166d9932631973554e54483accd90])) (.tip
    ([0x3166d993362c973954d54483b18d90])))) (.fork (.fork (.tip
    ([0x3166d9932631973554e54483accd90])) (.tip ([0x3166d993362d573254e54463b20d90]))) (.fork (.tip
    ([0x3166d993562c974654cd4483ae4d90])) (.tip ([0x3166d993362c973554e54483b18d90]))))) (.fork
    (.fork (.fork (.tip ([0x3166d9946632173554e54323accd90])) (.tip
    ([0x3166d993362d573955214463ac8d90]))) (.fork (.tip ([0x3166d993362d574854e54463ac8d90])) (.tip
    ([0x3166d993262d573955214333b18d90])))) (.fork (.fork (.tip
    ([0x3166d993362d574854e54463ac8d90])) (.tip ([0x3166d994662c973954d54483accd90]))) (.tip
    ([0x3166d9932632173554e54463accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9932631974854e54353accd90])) (.tip ([0x3166d9932631973954d54483accd90]))) (.fork (.tip
    ([0x3166d993262cd74854e54463ad4d90])) (.tip ([0x3166d993262e574854d54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d994862c973554e54463accd90])) (.tip ([0x3166d993362c973954d54463b20d90])))
    (.fork (.tip ([0x3166d9932631973554e54483accd90])) (.tip
    ([0x3166d994862c973554e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993362d573955214463ac8d90])) (.tip ([0x3166d993262d573954cd4463b20d90]))) (.fork (.tip
    ([0x3166d9933632173954d54323b18d90])) (.tip ([0x3166d993262d574854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d9932631973954d54483accd90])) (.tip ([0x3166d994862d573254e54463accd90])))
    (.tip ([0x3166d9932632173554e54333b18d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d9933632173554e54323b18d90]))) (.fork (.tip
    ([0x3166d993562c974854cd4393b18d90])) (.tip ([0x3166d993362c973554e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262d573354e54463b20d90])) (.tip ([0x3166d9932632173554e54463accd90])))
    (.fork (.tip ([0x3166d993562c974654e54483accd90])) (.tip
    ([0x3166d993562c973954cd4483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993262e574854d54463accd90])) (.tip ([0x3166d9932632173554e54333b18d90]))) (.fork (.tip
    ([0x3166d993562c973955214463accd90])) (.tip ([0x3166d993962c973354d54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993962c974854d54463accd90])) (.tip ([0x3166d993362c973554e54483b18d90])))
    (.tip ([0x3166d9933631973954d54483ac8d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993262d574855194393accd90])) (.tip ([0x3166d993362c973955214353b18d90]))) (.fork (.tip
    ([0x3166d993262cd74654d54483ae4d90])) (.tip ([0x3166d993262d573354e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262cd73955214463ad4d90])) (.tip ([0x3166d993362c973554e54483b18d90])))
    (.fork (.tip ([0x3166d9932631974854d54393accd90])) (.tip
    ([0x3166d994862c973954d54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993362c973954d54483b18d90])) (.tip ([0x3166d9933632173954d54463ac8d90]))) (.fork (.tip
    ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d993262cd73554e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993362c973554e54483b18d90])) (.tip ([0x3166d993362e573254d54483b18d90])))
    (.tip ([0x3166d993262d574854e54463accd90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993262cd73955214463ad4d90])) (.tip ([0x3166d993362d574854e54323b18d90]))) (.fork (.tip
    ([0x3166d993262cd74854d54393b18d90])) (.tip ([0x3166d993262cd74854d54393b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262d573955214463accd90])) (.tip ([0x3166d993962d574854c94463accd90])))
    (.fork (.tip ([0x3166d993362c974654d54483ae4d90])) (.tip
    ([0x3166d993962c973354d54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993262d573955214333b18d90])) (.tip ([0x3166d993262cd73954d54483b18d90]))) (.fork (.tip
    ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d993562c973955214333b18d90])))) (.fork
    (.fork (.tip ([0x3166d994662c974854e54353accd90])) (.tip ([0x3166d9932632173554e54333b18d90])))
    (.tip ([0x3166d993262e574854d54333b18d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9946632173954d54323accd90])) (.tip ([0x3166d993262cd74854d54393b18d90]))) (.fork (.tip
    ([0x3166d9932632173954d54333b18d90])) (.tip ([0x3166d993362d574654c94483ae4d90])))) (.fork
    (.fork (.tip ([0x3166d993262cd74854d54393b18d90])) (.tip ([0x3166d993962d573354c94463b20d90])))
    (.fork (.tip ([0x3166d9932631973554e54483accd90])) (.tip
    ([0x3166d994862d573254e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993262e573354d54463b20d90])) (.tip ([0x3166d993262d573955214463accd90]))) (.fork (.tip
    ([0x3166d993262d574654e54483accd90])) (.tip ([0x3166d993262cd73954d54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d994862c973954d54463accd90])) (.tip ([0x3166d993262d573954cd4483b18d90])))
    (.tip ([0x3166d993362d573955194483ac8d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993562c973955214333b18d90])) (.tip ([0x3166d9932631973954d54483accd90]))) (.fork (.tip
    ([0x3166d993262cd73954d54463b20d90])) (.tip ([0x3166d993562c974854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262d573955214463accd90])) (.tip ([0x3166d993262e573354d54463b20d90])))
    (.fork (.tip ([0x3166d993962d574654c94483accd90])) (.tip
    ([0x3166d993362d573254e54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993362d574854e54323b18d90])) (.tip ([0x3166d993262d573955214333b18d90]))) (.fork (.tip
    ([0x3166d993262e574654d54483accd90])) (.tip ([0x3166d993562c973354e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262d574855194393accd90])) (.tip ([0x3166d993362d573954c94483b18d90])))
    (.tip ([0x3166d9932631973554e54483accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9932632173554e54463accd90])) (.tip ([0x3166d9933631973954d54483ac8d90]))) (.fork (.tip
    ([0x3166d993362e574654d54483ac8d90])) (.tip ([0x3166d993362e573254d54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262d574854e54333b18d90])) (.tip ([0x3166d993262cd73954d54463b20d90])))
    (.tip ([0x3166d993262d574654e54483accd90])))) (.fork (.fork (.fork (.tip
    ([0x3166d994662c973954d54483accd90])) (.tip ([0x3166d993362c974854d54463ae4d90]))) (.fork (.tip
    ([0x3166d9932632173554e54463accd90])) (.tip ([0x3166d994662c973954d54483accd90])))) (.fork
    (.fork (.tip ([0x3166d994862c973554e54463accd90])) (.tip ([0x3166d993362c973954d54463b20d90])))
    (.tip ([0x3166d9932632173554e54463accd90])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3166d993362d574855194393ac8d90])) (.tip ([0x3166d993362e574854d54323b18d90])))
    (.fork (.tip ([0x3166d993262d574654e54483accd90])) (.tip ([0x3166d994862d573954c94463accd90]))))
    (.fork (.fork (.tip ([0x3166d993262d574654e54483accd90])) (.tip
    ([0x3166d993362d573954c94463b20d90]))) (.fork (.tip ([0x3166d993562c973954cd4483b18d90])) (.tip
    ([0x3166d993362c973954d54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d994662c974854e54353accd90])) (.tip ([0x3166d993262d574854cd4393b18d90]))) (.fork (.tip
    ([0x3166d993262e574854d54463accd90])) (.tip ([0x3166d9932632173954d54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d993362c974854e54353b18d90])) (.tip ([0x3166d994662c973954d54483accd90])))
    (.tip ([0x3166d993262cd73954d54483b18d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993262d573955194483accd90])) (.tip ([0x3166d9932631973954d54483accd90]))) (.fork (.tip
    ([0x3166d993262d574854e54333b18d90])) (.tip ([0x3166d993362c973954d54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262cd74855194393ad4d90])) (.tip ([0x3166d993362c973554e54463b20d90])))
    (.fork (.tip ([0x3166d993262d574654e54483accd90])) (.tip
    ([0x3166d994862c973554e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993262d573354e54463b20d90])) (.tip ([0x3166d993262d574854e54463accd90]))) (.fork (.tip
    ([0x3166d993362d574854e54323b18d90])) (.tip ([0x3166d993262d573955214333b18d90])))) (.fork
    (.fork (.tip ([0x3166d994662d573254e54483accd90])) (.tip ([0x3166d994862d573954c94463accd90])))
    (.tip ([0x3166d993262cd74654e54483ad4d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993362d574654e54483ac8d90])) (.tip ([0x3166d994662e573254d54483accd90]))) (.fork (.tip
    ([0x3166d993262d574854cd4463ae4d90])) (.tip ([0x3166d993962c974654d54483accd90])))) (.fork
    (.fork (.tip ([0x3166d993562c973354e54463b20d90])) (.tip ([0x3166d9932632173954d54463accd90])))
    (.fork (.tip ([0x3166d993562c973354e54483b18d90])) (.tip
    ([0x3166d993362d573954c94483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993262e573354d54463b20d90])) (.tip ([0x3166d993262cd74854e54353b18d90]))) (.fork (.tip
    ([0x3166d993262d574654e54483accd90])) (.tip ([0x3166d993962c973354d54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262cd73955214463ad4d90])) (.tip ([0x3166d993362c973554e54483b18d90])))
    (.tip ([0x3166d9933632173954d54463ac8d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9932631974854e54353accd90])) (.tip ([0x3166d993262cd73954d54483b18d90]))) (.fork (.tip
    ([0x3166d993562c973954cd4483b18d90])) (.tip ([0x3166d993362d573254e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262d574654e54483accd90])) (.tip ([0x3166d993362c974854e54463ad4d90])))
    (.tip ([0x3166d993262d573955194483accd90])))) (.fork (.fork (.fork (.tip
    ([0x3166d9932631974854e54353accd90])) (.tip ([0x3166d993362e574854d54463ac8d90]))) (.fork (.tip
    ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d993362c974654d54483ae4d90])))) (.fork
    (.fork (.tip ([0x3166d994662c973954d54483accd90])) (.tip ([0x3166d993362c974854d54463ae4d90])))
    (.tip ([0x3166d9932632173954d54463accd90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993262d573955214463accd90])) (.tip ([0x3166d993262cd73955214353b18d90]))) (.fork (.tip
    ([0x3166d993262cd74854e54463ad4d90])) (.tip ([0x3166d993362c974854e54353b18d90])))) (.fork
    (.fork (.tip ([0x3166d994662d574854e54323accd90])) (.tip ([0x3166d994862d573954c94463accd90])))
    (.fork (.tip ([0x3166d993362c973954d54483b18d90])) (.tip
    ([0x3166d993562c973354e54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d993562c973954cd4483b18d90]))) (.fork (.tip
    ([0x3166d9932632173954d54463accd90])) (.tip ([0x3166d9932632173954d54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d993262cd73955214353b18d90])))
    (.tip ([0x3166d9933631974854e54353ac8d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9932631974854d54393accd90])) (.tip ([0x3166d993262cd74854d54393b18d90]))) (.fork (.tip
    ([0x3166d993262d574854cd4463ae4d90])) (.tip ([0x3166d993362d573954c94483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262cd74854d54393b18d90])) (.tip ([0x3166d993362c974854d54393b18d90])))
    (.fork (.tip ([0x3166d993262cd74654e54483ad4d90])) (.tip
    ([0x3166d994862c973554e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993362e574854d54323b18d90])) (.tip ([0x3166d993362d573955214463ac8d90]))) (.fork (.tip
    ([0x3166d993962c974854d54463accd90])) (.tip ([0x3166d993262cd73554e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d994862c973954d54463accd90])) (.tip ([0x3166d993362c973954d54483b18d90])))
    (.tip ([0x3166d9933631973554e54483ac8d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9932631973955214353accd90])) (.tip ([0x3166d994662c974854d54393accd90]))) (.fork (.tip
    ([0x3166d993262e574854d54463accd90])) (.tip ([0x3166d993362c973554e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d994862e573254d54463accd90])) (.tip ([0x3166d993362c973954d54463b20d90])))
    (.fork (.tip ([0x3166d993262d574654e54483accd90])) (.tip
    ([0x3166d994862c973954d54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993262cd74854e54463ad4d90])) (.tip ([0x3166d993262d574854cd4463ae4d90]))) (.fork (.tip
    ([0x3166d993262d573955214333b18d90])) (.tip ([0x3166d993262e574854d54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d994662c974854e54353accd90])) (.tip ([0x3166d9932632173954d54463accd90])))
    (.tip ([0x3166d993262d573955194483accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9932631973955214353accd90])) (.tip ([0x3166d9933632173954d54463ac8d90]))) (.fork (.tip
    ([0x3166d993362d573955194483ac8d90])) (.tip ([0x3166d993262d574854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d993362d574855194393ac8d90])) (.tip ([0x3166d9932631974854d54393accd90])))
    (.tip ([0x3166d9932632173954d54463accd90])))) (.fork (.fork (.fork (.tip
    ([0x3166d994662d574854e54323accd90])) (.tip ([0x3166d993362c973954d54463b20d90]))) (.fork (.tip
    ([0x3166d9932631974854e54353accd90])) (.tip ([0x3166d994662c973554e54483accd90])))) (.fork
    (.fork (.tip ([0x3166d993262d573955194483accd90])) (.tip ([0x3166d993262d574854e54333b18d90])))
    (.tip ([0x3166d9932632173954d54463accd90]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3166d9933631974854e54353ac8d90])) (.tip
    ([0x3166d993262e574854d54463accd90]))) (.fork (.tip ([0x3166d9932631973554e54483accd90])) (.tip
    ([0x3166d994662d573954c94483accd90])))) (.fork (.fork (.tip
    ([0x3166d993262e574654d54483accd90])) (.tip ([0x3166d993362c973554e54463b20d90]))) (.fork (.tip
    ([0x3166d993562c974654cd4483ae4d90])) (.tip ([0x3166d993362d573254e54483b18d90]))))) (.fork
    (.fork (.fork (.tip ([0x3166d994662d574854e54323accd90])) (.tip
    ([0x3166d993262cd74854d54393b18d90]))) (.fork (.tip ([0x3166d993362c974854e54463ad4d90])) (.tip
    ([0x3166d9932632173954d54333b18d90])))) (.fork (.fork (.tip
    ([0x3166d993362d573955214463ac8d90])) (.tip ([0x3166d994662c973554e54483accd90]))) (.tip
    ([0x3166d993262cd74854d54393b18d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9932631973954d54483accd90])) (.tip ([0x3166d993262d573955194483accd90]))) (.fork (.tip
    ([0x3166d993262e574854d54333b18d90])) (.tip ([0x3166d993562c974854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d9932632173554e54463accd90])) (.tip ([0x3166d993362d573954c94463b20d90])))
    (.fork (.tip ([0x3166d9932631973554e54483accd90])) (.tip
    ([0x3166d994862d573254e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993362c973955214463ad4d90])) (.tip ([0x3166d993262d573954cd4463b20d90]))) (.fork (.tip
    ([0x3166d993362c973954d54483b18d90])) (.tip ([0x3166d993562c974854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d994662c973554e54483accd90])) (.tip ([0x3166d994862c973554e54463accd90])))
    (.tip ([0x3166d993362e574654d54483ac8d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993262e574654d54483accd90])) (.tip ([0x3166d9946632173554e54323accd90]))) (.fork (.tip
    ([0x3166d993562c973954cd4483b18d90])) (.tip ([0x3166d993362c973954d54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262d573354e54463b20d90])) (.tip ([0x3166d993262d573955214463accd90])))
    (.fork (.tip ([0x3166d993562c973955194483accd90])) (.tip
    ([0x3166d993362c973954d54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993262d573354e54463b20d90])) (.tip ([0x3166d993262d574854e54333b18d90]))) (.fork (.tip
    ([0x3166d993262d574654e54483accd90])) (.tip ([0x3166d993262e573354d54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262cd74854e54353b18d90])) (.tip ([0x3166d993362d573254e54483b18d90])))
    (.tip ([0x3166d993362e574854d54463ac8d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9932631974854e54353accd90])) (.tip ([0x3166d993362c973954d54483b18d90]))) (.fork (.tip
    ([0x3166d993262d573954cd4483b18d90])) (.tip ([0x3166d993362d573954c94483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262cd74654e54483ad4d90])) (.tip ([0x3166d993362c974854d54463ae4d90])))
    (.tip ([0x3166d9932631973954d54483accd90])))) (.fork (.fork (.fork (.tip
    ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d993362d574854e54463ac8d90]))) (.fork (.tip
    ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d993362d573954c94483b18d90])))) (.fork
    (.fork (.tip ([0x3166d994662c973954d54483accd90])) (.tip ([0x3166d993362d574854c94463ae4d90])))
    (.tip ([0x3166d993262d573955214463accd90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993262d574855194393accd90])) (.tip ([0x3166d9933632173954d54323b18d90]))) (.fork (.tip
    ([0x3166d993262cd73554e54483b18d90])) (.tip ([0x3166d993362d574854c94393b18d90])))) (.fork
    (.fork (.tip ([0x3166d994662e574854d54323accd90])) (.tip ([0x3166d993962c974854d54463accd90])))
    (.fork (.tip ([0x3166d993362d574654c94483ae4d90])) (.tip
    ([0x3166d993562c973354e54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993562c973354e54483b18d90])) (.tip ([0x3166d993262d573954cd4483b18d90]))) (.fork (.tip
    ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d9932632173554e54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d994662c973955214353accd90])) (.tip ([0x3166d993262cd74854e54353b18d90])))
    (.tip ([0x3166d9932632173554e54333b18d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9932631974854e54353accd90])) (.tip ([0x3166d993262d574854cd4393b18d90]))) (.fork (.tip
    ([0x3166d993262cd74854d54463ae4d90])) (.tip ([0x3166d993362c974654d54483ae4d90])))) (.fork
    (.fork (.tip ([0x3166d993262d574854cd4393b18d90])) (.tip ([0x3166d993962c973354d54463b20d90])))
    (.fork (.tip ([0x3166d993262d574654e54483accd90])) (.tip
    ([0x3166d994862d573254e54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993262d574854e54333b18d90])) (.tip ([0x3166d993262d573955214463accd90]))) (.fork (.tip
    ([0x3166d993262e574854d54463accd90])) (.tip ([0x3166d993262d573354e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d994862d573954c94463accd90])) (.tip ([0x3166d993362c973954d54483b18d90])))
    (.tip ([0x3166d993362c973955194483ad4d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993262cd73955214353b18d90])) (.tip ([0x3166d993262d573955194483accd90]))) (.fork (.tip
    ([0x3166d993262cd74854e54463ad4d90])) (.tip ([0x3166d993962c973354d54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262d573955214463accd90])) (.tip ([0x3166d994862e573254d54463accd90])))
    (.fork (.tip ([0x3166d993562c973955194483accd90])) (.tip
    ([0x3166d994862c973954d54333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993362e574854d54323b18d90])) (.tip ([0x3166d993262cd73955214353b18d90]))) (.fork (.tip
    ([0x3166d993962c974654d54483accd90])) (.tip ([0x3166d993262d573354e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d9932631974854d54393accd90])) (.tip ([0x3166d993262e574854d54463accd90])))
    (.tip ([0x3166d9932631973954d54483accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9946632173954d54323accd90])) (.tip ([0x3166d993362d573955194483ac8d90]))) (.fork (.tip
    ([0x3166d993262d573354e54483b18d90])) (.tip ([0x3166d993262d574854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262d573354e54483b18d90])) (.tip ([0x3166d993262cd73554e54463b20d90])))
    (.tip ([0x3166d993262e574854d54463accd90])))) (.fork (.fork (.fork (.tip
    ([0x3166d9932631973955214353accd90])) (.tip ([0x3166d993362d573954c94463b20d90]))) (.fork (.tip
    ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d994662c973554e54483accd90])))) (.fork
    (.fork (.tip ([0x3166d9932631973954d54483accd90])) (.tip ([0x3166d993362c973954d54463b20d90])))
    (.tip ([0x3166d993262d574854e54463accd90])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3166d993362c974855194393ad4d90])) (.tip ([0x3166d993262cd74854e54353b18d90])))
    (.fork (.tip ([0x3166d994862d573254e54333b18d90])) (.tip ([0x3166d993262cd74654d54483ae4d90]))))
    (.fork (.fork (.tip ([0x3166d993262d574854e54463accd90])) (.tip
    ([0x3166d993362c973954d54463b20d90]))) (.fork (.tip ([0x3166d993362d574654e54483ac8d90])) (.tip
    ([0x3166d993362d573954c94483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993562c974854e54333b18d90])) (.tip ([0x3166d993262cd74854e54353b18d90]))) (.fork (.tip
    ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d993262d573955214333b18d90])))) (.fork
    (.fork (.tip ([0x3166d993362c973955214353b18d90])) (.tip ([0x3166d994862c973954d54333b18d90])))
    (.tip ([0x3166d993262cd74854e54353b18d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993562c973955194483accd90])) (.tip ([0x3166d9932632173954d54463accd90]))) (.fork (.tip
    ([0x3166d993262cd74854e54353b18d90])) (.tip ([0x3166d993362d573954c94483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262cd73955194483ad4d90])) (.tip ([0x3166d993362d573254e54463b20d90])))
    (.fork (.tip ([0x3166d993262d574654e54483accd90])) (.tip
    ([0x3166d994862d573954c94333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993262cd73554e54463b20d90])) (.tip ([0x3166d993262d574854e54463accd90]))) (.fork (.tip
    ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d993562c973955214333b18d90])))) (.fork
    (.fork (.tip ([0x3166d993962d574854c94463accd90])) (.tip ([0x3166d993362d574854c94393b18d90])))
    (.tip ([0x3166d9933631973954d54483ac8d90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993262d574654e54483accd90])) (.tip ([0x3166d993262cd74854d54463ae4d90]))) (.fork (.tip
    ([0x3166d993262d573954cd4463b20d90])) (.tip ([0x3166d993962d574654c94483accd90])))) (.fork
    (.fork (.tip ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d993262cd73954d54463b20d90])))
    (.fork (.tip ([0x3166d993562c974654e54483accd90])) (.tip
    ([0x3166d993362c973554e54483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993962c973354d54463b20d90])) (.tip ([0x3166d9932632173954d54333b18d90]))) (.fork (.tip
    ([0x3166d993562c974654e54483accd90])) (.tip ([0x3166d993262d573354e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d9932631974854d54393accd90])) (.tip ([0x3166d993362c973954d54483b18d90])))
    (.tip ([0x3166d9932631973954d54483accd90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9932631973554e54483accd90])) (.tip ([0x3166d993362c973554e54483b18d90]))) (.fork (.tip
    ([0x3166d993262cd74654e54483ad4d90])) (.tip ([0x3166d993362c973554e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262e574854d54333b18d90])) (.tip ([0x3166d993362c974854d54463ae4d90])))
    (.tip ([0x3166d9932631973554e54483accd90])))) (.fork (.fork (.fork (.tip
    ([0x3166d9946632173954d54323accd90])) (.tip ([0x3166d993362d574854c94463ae4d90]))) (.fork (.tip
    ([0x3166d993562c974854e54463accd90])) (.tip ([0x3166d993362c973954d54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d994662c973554e54483accd90])) (.tip ([0x3166d993362d573954c94463b20d90])))
    (.tip ([0x3166d9932632173554e54463accd90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993562c973955194483accd90])) (.tip ([0x3166d9933632173554e54323b18d90]))) (.fork (.tip
    ([0x3166d993262cd73554e54463b20d90])) (.tip ([0x3166d993362c974854d54393b18d90])))) (.fork
    (.fork (.tip ([0x3166d994662d573955214323accd90])) (.tip ([0x3166d994862c973954d54463accd90])))
    (.fork (.tip ([0x3166d993362c973954d54483b18d90])) (.tip
    ([0x3166d993562c973954cd4483b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993262d573955214463accd90])) (.tip ([0x3166d993262cd73554e54483b18d90]))) (.fork (.tip
    ([0x3166d993262d573955214463accd90])) (.tip ([0x3166d993262e573354d54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d993362c973955214353b18d90])))
    (.tip ([0x3166d9933631973955214353ac8d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993262d574855194393accd90])) (.tip ([0x3166d993362c974854e54353b18d90]))) (.fork (.tip
    ([0x3166d993262cd74854d54463ae4d90])) (.tip ([0x3166d993362c973954d54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d993262cd74854e54463ad4d90])) (.tip ([0x3166d993362c973954d54483b18d90])))
    (.fork (.tip ([0x3166d993262cd73955194483ad4d90])) (.tip
    ([0x3166d994862d573954c94333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993362e573254d54483b18d90])) (.tip ([0x3166d993362c973955214463ad4d90]))) (.fork (.tip
    ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d993262d573354e54483b18d90])))) (.fork
    (.fork (.tip ([0x3166d994862c973554e54463accd90])) (.tip ([0x3166d993362d573254e54483b18d90])))
    (.tip ([0x3166d993262d574854e54463accd90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3166d993362d574854e54463ac8d90])) (.tip ([0x3166d994662c974854e54353accd90]))) (.fork (.tip
    ([0x3166d993262d574854e54463accd90])) (.tip ([0x3166d993962c974854d54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d994862d573254e54463accd90])) (.tip ([0x3166d993362d573954c94463b20d90])))
    (.fork (.tip ([0x3166d993262d573955194483accd90])) (.tip
    ([0x3166d994862d573954c94333b18d90]))))) (.fork (.fork (.fork (.tip
    ([0x3166d993362e574854d54463ac8d90])) (.tip ([0x3166d993262d574854cd4463ae4d90]))) (.fork (.tip
    ([0x3166d993362d573955214323b18d90])) (.tip ([0x3166d993562c974854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d994662c973954d54483accd90])) (.tip ([0x3166d993262d573955214463accd90])))
    (.tip ([0x3166d9932632173954d54333b18d90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3166d9946632173554e54323accd90])) (.tip ([0x3166d9933632173954d54463ac8d90]))) (.fork (.tip
    ([0x3166d993362c973955194483ad4d90])) (.tip ([0x3166d993262d574854e54333b18d90])))) (.fork
    (.fork (.tip ([0x3166d993362d573955194483ac8d90])) (.tip ([0x3166d993262e574854d54463accd90])))
    (.tip ([0x3166d993262d573955214463accd90])))) (.fork (.fork (.fork (.tip
    ([0x3166d993262d574654e54483accd90])) (.tip ([0x3166d993362d573254e54463b20d90]))) (.fork (.tip
    ([0x3166d994662d573254e54483accd90])) (.tip ([0x3166d993962c974654d54483accd90])))) (.fork
    (.fork (.tip ([0x3166d9932631973554e54483accd90])) (.tip ([0x3166d993362d573954c94483b18d90])))
    (.tip ([0x3166d993262d573955214463accd90])))))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xd974855194393ad4d8a])) (.tip ([0xd973554e54463b20d8a]))) (.tip
    ([0xd573654e54483b18d8a]))) (.fork (.fork (.tip ([0xd573654e54463b20d8a])) (.tip
    ([0xd573955214363b18d8a]))) (.tip ([0x12173554e54463ad8d8a])))) (.fork (.fork (.fork (.tip
    ([0xd573955214363b18d8a])) (.tip ([0xd573954d94483b18d8a]))) (.tip ([0xd573954d94483b18d8a])))
    (.fork (.fork (.tip ([0xd573955194483ad8d8a])) (.tip ([0xd973954d54483b18d8a]))) (.tip
    ([0xd973954d54483b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xd574855194393ad8d8a])) (.tip
    ([0xd573954d94463b20d8a]))) (.tip ([0xd574654e54483ad8d8a]))) (.fork (.fork (.tip
    ([0xd574855194393ad8d8a])) (.tip ([0xd573654e54483b18d8a]))) (.tip ([0xe574654d54483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0x11973954d54483ad8d8a])) (.tip ([0xe574854d54363b18d8a]))) (.tip
    ([0xd573955194483ad8d8a]))) (.fork (.tip ([0xd574854e54463ad8d8a])) (.tip
    ([0xd973955214353b18d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd574654e54483ad8d8a])) (.tip ([0xd573954d94463b20d8a]))) (.tip ([0xd573955214463ad8d8a])))
    (.fork (.fork (.tip ([0xd574855194393ad8d8a])) (.tip ([0xd573654e54483b18d8a]))) (.tip
    ([0x12173554e54363b18d8a])))) (.fork (.fork (.fork (.tip ([0xd973955214463ad4d8a])) (.tip
    ([0xd974854d54463ae4d8a]))) (.tip ([0xd573955194483ad8d8a]))) (.fork (.fork (.tip
    ([0xd973554e54483b18d8a])) (.tip ([0x12173554e54363b18d8a]))) (.tip
    ([0xd573954d94483b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0x12173954d54463ad8d8a]))
    (.tip ([0xd973554e54483b18d8a]))) (.tip ([0xd574854e54463ad8d8a]))) (.fork (.fork (.tip
    ([0x12173554e54463ad8d8a])) (.tip ([0xd973554e54483b18d8a]))) (.tip ([0xd974854e54353b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xd573654e54463b20d8a])) (.tip ([0xd573654e54483b18d8a]))) (.tip
    ([0xd574654e54483ad8d8a]))) (.fork (.tip ([0xd974854d54463ae4d8a])) (.tip
    ([0xe574854d54463ad8d8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd974654e54483ad4d8a])) (.tip ([0xd573955214463ad8d8a]))) (.tip ([0xd574854e54463ad8d8a])))
    (.fork (.fork (.tip ([0xd574854d94393b18d8a])) (.tip ([0xe573654d54483b18d8a]))) (.tip
    ([0x11973955214353ad8d8a])))) (.fork (.fork (.fork (.tip ([0xd573654e54463b20d8a])) (.tip
    ([0xd973554e54463b20d8a]))) (.tip ([0xd574654d94483ae4d8a]))) (.fork (.fork (.tip
    ([0x11973554e54483ad8d8a])) (.tip ([0xd573654e54483b18d8a]))) (.tip
    ([0x12173554e54463ad8d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0x11974854e54353ad8d8a]))
    (.tip ([0xd973554e54483b18d8a]))) (.tip ([0xd574854e54463ad8d8a]))) (.fork (.fork (.tip
    ([0xd574654e54483ad8d8a])) (.tip ([0x11973954d54483ad8d8a]))) (.tip
    ([0x12173554e54363b18d8a])))) (.fork (.fork (.fork (.tip ([0xe574654d54483ad8d8a])) (.tip
    ([0xd574654d94483ae4d8a]))) (.tip ([0xd974654e54483ad4d8a]))) (.fork (.tip
    ([0xd574854e54363b18d8a])) (.tip ([0xd573955214463ad8d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xd573955194483ad8d8a])) (.tip ([0xe573654d54463b20d8a]))) (.tip
    ([0xd573955214363b18d8a]))) (.fork (.fork (.tip ([0x11973955214353ad8d8a])) (.tip
    ([0xd973955214353b18d8a]))) (.tip ([0xd974854e54463ad4d8a])))) (.fork (.fork (.fork (.tip
    ([0xd973954d54483b18d8a])) (.tip ([0xd974854d54393b18d8a]))) (.tip ([0xd574654e54483ad8d8a])))
    (.fork (.fork (.tip ([0xd574854d94463ae4d8a])) (.tip ([0x12173554e54363b18d8a]))) (.tip
    ([0xd974854e54353b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xd574854e54463ad8d8a])) (.tip
    ([0xd973554e54483b18d8a]))) (.tip ([0x11974854e54353ad8d8a]))) (.fork (.fork (.tip
    ([0xd974854e54353b18d8a])) (.tip ([0xe573654d54483b18d8a]))) (.tip ([0x12173954d54463ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xd573955214463ad8d8a])) (.tip ([0xd574854e54363b18d8a]))) (.tip
    ([0xd574654e54483ad8d8a]))) (.fork (.tip ([0xd974654d54483ae4d8a])) (.tip
    ([0xd573954d94463b20d8a])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd974855194393ad4d8a])) (.tip ([0xd973954d54463b20d8a]))) (.tip ([0xd974854e54463ad4d8a])))
    (.fork (.fork (.tip ([0xd974855194393ad4d8a])) (.tip ([0x12173554e54363b18d8a]))) (.tip
    ([0xe574854d54363b18d8a])))) (.fork (.fork (.fork (.tip ([0xd573955214463ad8d8a])) (.tip
    ([0x12173954d54463ad8d8a]))) (.tip ([0xd974654d54483ae4d8a]))) (.fork (.fork (.tip
    ([0x11973554e54483ad8d8a])) (.tip ([0xd973554e54483b18d8a]))) (.tip
    ([0xd573955194483ad8d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xd574855194393ad8d8a])) (.tip
    ([0xe573654d54463b20d8a]))) (.tip ([0xe574854d54463ad8d8a]))) (.fork (.fork (.tip
    ([0x11973954d54483ad8d8a])) (.tip ([0xd974654d54483ae4d8a]))) (.tip ([0xd973955214353b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xd574654e54483ad8d8a])) (.tip ([0xd973954d54483b18d8a]))) (.tip
    ([0x11973554e54483ad8d8a]))) (.fork (.tip ([0xe574854d54363b18d8a])) (.tip
    ([0xd573954d94463b20d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11973955214353ad8d8a])) (.tip ([0xd973954d54463b20d8a]))) (.tip ([0xe574654d54483ad8d8a])))
    (.fork (.fork (.tip ([0xd974854e54353b18d8a])) (.tip ([0xd574854e54363b18d8a]))) (.tip
    ([0xd973955194483ad4d8a])))) (.fork (.fork (.fork (.tip ([0xd973554e54463b20d8a])) (.tip
    ([0xd973954d54463b20d8a]))) (.tip ([0xd573654e54483b18d8a]))) (.fork (.fork (.tip
    ([0xd973554e54463b20d8a])) (.tip ([0x12173554e54363b18d8a]))) (.tip
    ([0xd973554e54483b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xd973955214353b18d8a])) (.tip
    ([0xd974854e54353b18d8a]))) (.tip ([0x12173554e54463ad8d8a]))) (.fork (.fork (.tip
    ([0x11973954d54483ad8d8a])) (.tip ([0xd973954d54483b18d8a]))) (.tip ([0xd573955194483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xd574854e54463ad8d8a])) (.tip ([0xe573654d54483b18d8a]))) (.tip
    ([0x11974854d54393ad8d8a]))) (.fork (.tip ([0xd574854d94463ae4d8a])) (.tip
    ([0xd574854d94463ae4d8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd574854e54463ad8d8a])) (.tip ([0x12173554e54463ad8d8a]))) (.tip ([0xd974854e54463ad4d8a])))
    (.fork (.fork (.tip ([0xd974854d54393b18d8a])) (.tip ([0xe573654d54483b18d8a]))) (.tip
    ([0x11973554e54483ad8d8a])))) (.fork (.fork (.fork (.tip ([0xd574854e54363b18d8a])) (.tip
    ([0xd573654e54483b18d8a]))) (.tip ([0xd973954d54483b18d8a]))) (.fork (.fork (.tip
    ([0xd574654e54483ad8d8a])) (.tip ([0x12173954d54363b18d8a]))) (.tip
    ([0xd974854e54353b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0x12173554e54463ad8d8a]))
    (.tip ([0xd973954d54463b20d8a]))) (.tip ([0xd574854e54463ad8d8a]))) (.fork (.fork (.tip
    ([0xd573955214463ad8d8a])) (.tip ([0x11973554e54483ad8d8a]))) (.tip
    ([0x11973954d54483ad8d8a])))) (.fork (.fork (.fork (.tip ([0xd573955214463ad8d8a])) (.tip
    ([0xd973954d54483b18d8a]))) (.tip ([0x11973554e54483ad8d8a]))) (.fork (.tip
    ([0xd974854e54353b18d8a])) (.tip ([0x12173954d54463ad8d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x11974854e54353ad8d8a])) (.tip ([0xd573954d94463b20d8a]))) (.tip
    ([0xd574854e54463ad8d8a]))) (.fork (.fork (.tip ([0xd973955214463ad4d8a])) (.tip
    ([0xd573654e54483b18d8a]))) (.tip ([0x12173554e54463ad8d8a])))) (.fork (.fork (.fork (.tip
    ([0xd574854e54463ad8d8a])) (.tip ([0xe574654d54483ad8d8a]))) (.tip ([0xd574654e54483ad8d8a])))
    (.fork (.fork (.tip ([0xe574854d54463ad8d8a])) (.tip ([0x12173954d54363b18d8a]))) (.tip
    ([0x12173954d54363b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0x11974854e54353ad8d8a]))
    (.tip ([0xd973554e54483b18d8a]))) (.tip ([0xd574654d94483ae4d8a]))) (.fork (.fork (.tip
    ([0xd973554e54463b20d8a])) (.tip ([0xd573954d94483b18d8a]))) (.tip ([0xd974854d54393b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xd573654e54463b20d8a])) (.tip ([0xd574854e54363b18d8a]))) (.tip
    ([0xd974654e54483ad4d8a]))) (.fork (.tip ([0xd573954d94483b18d8a])) (.tip
    ([0xd573654e54463b20d8a]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11974854d54393ad8d8a])) (.tip ([0xd573954d94463b20d8a]))) (.tip ([0xd973955194483ad4d8a])))
    (.fork (.fork (.tip ([0x12173554e54463ad8d8a])) (.tip ([0xd573955214363b18d8a]))) (.tip
    ([0xd973954d54483b18d8a])))) (.fork (.fork (.fork (.tip ([0xe573654d54483b18d8a])) (.tip
    ([0xe574854d54463ad8d8a]))) (.tip ([0xd574654e54483ad8d8a]))) (.fork (.fork (.tip
    ([0xd573954d94483b18d8a])) (.tip ([0xd573954d94483b18d8a]))) (.tip ([0xd573955194483ad8d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xd574855194393ad8d8a])) (.tip ([0xd573654e54463b20d8a])))
    (.tip ([0xd574654e54483ad8d8a]))) (.fork (.fork (.tip ([0x11974854d54393ad8d8a])) (.tip
    ([0xd973554e54483b18d8a]))) (.tip ([0xd974854e54353b18d8a])))) (.fork (.fork (.fork (.tip
    ([0x11973955214353ad8d8a])) (.tip ([0xd973954d54483b18d8a]))) (.tip ([0x11973554e54483ad8d8a])))
    (.fork (.tip ([0xd974854e54463ad4d8a])) (.tip ([0xd574854d94463ae4d8a])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0xd973955214353b18d8a])) (.tip ([0x12173954d54463ad8d8a]))) (.tip
    ([0xd574654e54483ad8d8a]))) (.fork (.fork (.tip ([0xd574854e54463ad8d8a])) (.tip
    ([0xd573654e54483b18d8a]))) (.tip ([0xd573955194483ad8d8a])))) (.fork (.fork (.fork (.tip
    ([0xd973955214463ad4d8a])) (.tip ([0xd973954d54463b20d8a]))) (.tip ([0xd973955194483ad4d8a])))
    (.fork (.fork (.tip ([0xd974854e54463ad4d8a])) (.tip ([0xd574854e54363b18d8a]))) (.tip
    ([0xd573954d94483b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0x11973955214353ad8d8a]))
    (.tip ([0x12173554e54363b18d8a]))) (.tip ([0xd574854e54363b18d8a]))) (.fork (.fork (.tip
    ([0xd973554e54483b18d8a])) (.tip ([0xd573654e54483b18d8a]))) (.tip ([0x11973954d54483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xd573654e54463b20d8a])) (.tip ([0xd973554e54483b18d8a]))) (.tip
    ([0xd974654e54483ad4d8a]))) (.fork (.tip ([0xd574854d94463ae4d8a])) (.tip
    ([0xe574854d54463ad8d8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd573955194483ad8d8a])) (.tip ([0x12173954d54463ad8d8a]))) (.tip ([0xd574854e54463ad8d8a])))
    (.fork (.fork (.tip ([0xd974854d54393b18d8a])) (.tip ([0xe573654d54483b18d8a]))) (.tip
    ([0x12173954d54463ad8d8a])))) (.fork (.fork (.fork (.tip ([0xe573654d54463b20d8a])) (.tip
    ([0xd573954d94483b18d8a]))) (.tip ([0xd973954d54483b18d8a]))) (.fork (.fork (.tip
    ([0xd973554e54483b18d8a])) (.tip ([0x12173954d54363b18d8a]))) (.tip
    ([0xd574854d94393b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0x11973554e54483ad8d8a]))
    (.tip ([0xd974854e54463ad4d8a]))) (.tip ([0xd974854e54463ad4d8a]))) (.fork (.fork (.tip
    ([0x12173954d54463ad8d8a])) (.tip ([0x11973554e54483ad8d8a]))) (.tip
    ([0xd974854d54463ae4d8a])))) (.fork (.fork (.fork (.tip ([0xd574654e54483ad8d8a])) (.tip
    ([0xd974654d54483ae4d8a]))) (.tip ([0xd574654e54483ad8d8a]))) (.fork (.tip
    ([0xd974854e54353b18d8a])) (.tip ([0xd973955214463ad4d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xd573955194483ad8d8a])) (.tip ([0xd973954d54463b20d8a]))) (.tip
    ([0xd973954d54483b18d8a]))) (.fork (.fork (.tip ([0xe574854d54463ad8d8a])) (.tip
    ([0xd973954d54483b18d8a]))) (.tip ([0x12173554e54463ad8d8a])))) (.fork (.fork (.fork (.tip
    ([0xd973954d54483b18d8a])) (.tip ([0xd973554e54483b18d8a]))) (.tip ([0xd573955194483ad8d8a])))
    (.fork (.fork (.tip ([0xd973954d54463b20d8a])) (.tip ([0xd573955214363b18d8a]))) (.tip
    ([0x12173954d54363b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xd574854e54363b18d8a]))
    (.tip ([0xd573654e54483b18d8a]))) (.tip ([0xd573654e54483b18d8a]))) (.fork (.fork (.tip
    ([0x12173554e54463ad8d8a])) (.tip ([0xd573654e54483b18d8a]))) (.tip ([0xd574854d94393b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xd573955214463ad8d8a])) (.tip ([0xd574854e54363b18d8a]))) (.tip
    ([0xd574654e54483ad8d8a]))) (.fork (.tip ([0xd573954d94483b18d8a])) (.tip
    ([0xd973954d54463b20d8a])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd974854e54463ad4d8a])) (.tip ([0xe574854d54463ad8d8a]))) (.tip ([0xe574854d54463ad8d8a])))
    (.fork (.fork (.tip ([0xd974854d54393b18d8a])) (.tip ([0x12173954d54363b18d8a]))) (.tip
    ([0x12173954d54363b18d8a])))) (.fork (.fork (.fork (.tip ([0xe574854d54463ad8d8a])) (.tip
    ([0xd573955214463ad8d8a]))) (.tip ([0xd574654d94483ae4d8a]))) (.fork (.fork (.tip
    ([0x11973554e54483ad8d8a])) (.tip ([0xd573654e54483b18d8a]))) (.tip
    ([0xd573955214463ad8d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0x11974854e54353ad8d8a]))
    (.tip ([0xd974854d54393b18d8a]))) (.tip ([0xd574854e54463ad8d8a]))) (.fork (.fork (.tip
    ([0x11973954d54483ad8d8a])) (.tip ([0xd973954d54483b18d8a]))) (.tip
    ([0x12173554e54363b18d8a])))) (.fork (.fork (.fork (.tip ([0x11973554e54483ad8d8a])) (.tip
    ([0xd573954d94483b18d8a]))) (.tip ([0xd574654e54483ad8d8a]))) (.fork (.tip
    ([0xe574854d54363b18d8a])) (.tip ([0xd574854e54463ad8d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x11973954d54483ad8d8a])) (.tip ([0xe573654d54463b20d8a]))) (.tip
    ([0xe574654d54483ad8d8a]))) (.fork (.fork (.tip ([0x11974854e54353ad8d8a])) (.tip
    ([0xd573955214363b18d8a]))) (.tip ([0xd574854e54463ad8d8a])))) (.fork (.fork (.fork (.tip
    ([0xe573654d54463b20d8a])) (.tip ([0xd574854e54363b18d8a]))) (.tip ([0xd574654e54483ad8d8a])))
    (.fork (.fork (.tip ([0xd573954d94483b18d8a])) (.tip ([0xd574854e54363b18d8a]))) (.tip
    ([0xd574854e54363b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0x12173554e54463ad8d8a]))
    (.tip ([0xd973955214353b18d8a]))) (.tip ([0xd574854e54463ad8d8a]))) (.fork (.fork (.tip
    ([0x11973954d54483ad8d8a])) (.tip ([0xd573954d94483b18d8a]))) (.tip
    ([0x11973954d54483ad8d8a])))) (.fork (.fork (.fork (.tip ([0xd573955214463ad8d8a])) (.tip
    ([0xe574854d54363b18d8a]))) (.tip ([0x11973554e54483ad8d8a]))) (.fork (.tip
    ([0xd974854d54463ae4d8a])) (.tip ([0xd974854d54463ae4d8a]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xe574654d54483ad8d8a])) (.tip ([0xd573955214463ad8d8a]))) (.tip
    ([0x12173954d54463ad8d8a]))) (.fork (.fork (.tip ([0xd973955214463ad4d8a])) (.tip
    ([0xd573654e54483b18d8a]))) (.tip ([0xd573955194483ad8d8a])))) (.fork (.fork (.fork (.tip
    ([0xd974854e54463ad4d8a])) (.tip ([0xd574854d94463ae4d8a]))) (.tip ([0xd574654e54483ad8d8a])))
    (.fork (.fork (.tip ([0xd974854d54393b18d8a])) (.tip ([0xd573955214363b18d8a]))) (.tip
    ([0xd973954d54483b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0x12173554e54463ad8d8a]))
    (.tip ([0x11974854d54393ad8d8a]))) (.tip ([0xd574854e54463ad8d8a]))) (.fork (.fork (.tip
    ([0x12173954d54463ad8d8a])) (.tip ([0xe574654d54483ad8d8a]))) (.tip ([0xd573955194483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xd574854e54463ad8d8a])) (.tip ([0xd573654e54483b18d8a]))) (.tip
    ([0xd973554e54483b18d8a]))) (.fork (.tip ([0x12173954d54363b18d8a])) (.tip
    ([0x12173954d54463ad8d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11974854d54393ad8d8a])) (.tip ([0xd573954d94463b20d8a]))) (.tip ([0xd574854e54463ad8d8a])))
    (.fork (.fork (.tip ([0x11974854d54393ad8d8a])) (.tip ([0xd973554e54483b18d8a]))) (.tip
    ([0x12173954d54463ad8d8a])))) (.fork (.fork (.fork (.tip ([0x11974854e54353ad8d8a])) (.tip
    ([0xe574854d54363b18d8a]))) (.tip ([0xd974654e54483ad4d8a]))) (.fork (.tip
    ([0xe574854d54463ad8d8a])) (.tip ([0xd573955214363b18d8a]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xd574854e54363b18d8a])) (.tip ([0xd973954d54483b18d8a]))) (.tip ([0xd574654d94483ae4d8a])))
    (.fork (.fork (.tip ([0x11973954d54483ad8d8a])) (.tip ([0xd573954d94483b18d8a]))) (.tip
    ([0xd973954d54483b18d8a])))) (.fork (.fork (.fork (.tip ([0x12173554e54463ad8d8a])) (.tip
    ([0x12173954d54363b18d8a]))) (.tip ([0x12173954d54463ad8d8a]))) (.fork (.tip
    ([0xe574654d54483ad8d8a])) (.tip ([0xd573654e54463b20d8a])))))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0xd973955194483ad4d8a])) (.tip
    ([0xd573954d94463b20d8a]))) (.tip ([0xd573654e54483b18d8a]))) (.fork (.fork (.tip
    ([0x12173554e54463ad8d8a])) (.tip ([0xd573955214363b18d8a]))) (.tip ([0xd974854d54393b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xd573654e54483b18d8a])) (.tip ([0xe574854d54463ad8d8a]))) (.tip
    ([0xd574654e54483ad8d8a]))) (.fork (.fork (.tip ([0xd573955194483ad8d8a])) (.tip
    ([0xd973954d54483b18d8a]))) (.tip ([0x11973954d54483ad8d8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xd574855194393ad8d8a])) (.tip ([0xd973554e54463b20d8a]))) (.tip
    ([0xd574654e54483ad8d8a]))) (.fork (.fork (.tip ([0x11974854d54393ad8d8a])) (.tip
    ([0xd973554e54483b18d8a]))) (.tip ([0xe574654d54483ad8d8a])))) (.fork (.fork (.fork (.tip
    ([0x11973955214353ad8d8a])) (.tip ([0xe574854d54363b18d8a]))) (.tip ([0x11973554e54483ad8d8a])))
    (.fork (.tip ([0xd574854e54463ad8d8a])) (.tip ([0xd574854d94463ae4d8a])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0xd974854e54353b18d8a])) (.tip ([0x12173954d54463ad8d8a]))) (.tip
    ([0xd574654e54483ad8d8a]))) (.fork (.fork (.tip ([0xd573955194483ad8d8a])) (.tip
    ([0xd573654e54483b18d8a]))) (.tip ([0xd974654e54483ad4d8a])))) (.fork (.fork (.fork (.tip
    ([0xd973955214463ad4d8a])) (.tip ([0xd573954d94463b20d8a]))) (.tip ([0xd573955194483ad8d8a])))
    (.fork (.fork (.tip ([0xd974854d54463ae4d8a])) (.tip ([0xd574854e54363b18d8a]))) (.tip
    ([0xd573954d94483b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xd573955214363b18d8a])) (.tip
    ([0xd973954d54483b18d8a]))) (.tip ([0xd974854e54463ad4d8a]))) (.fork (.fork (.tip
    ([0x12173554e54463ad8d8a])) (.tip ([0xd573654e54483b18d8a]))) (.tip
    ([0x11973954d54483ad8d8a])))) (.fork (.fork (.fork (.tip ([0xd573654e54463b20d8a])) (.tip
    ([0xd973554e54483b18d8a]))) (.tip ([0xd974654e54483ad4d8a]))) (.fork (.tip
    ([0xd974854d54463ae4d8a])) (.tip ([0xe574854d54463ad8d8a]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xd574855194393ad8d8a])) (.tip ([0xd573955214463ad8d8a]))) (.tip
    ([0xd574854e54463ad8d8a]))) (.fork (.fork (.tip ([0xd574854d94393b18d8a])) (.tip
    ([0xe573654d54483b18d8a]))) (.tip ([0x11973954d54483ad8d8a])))) (.fork (.fork (.fork (.tip
    ([0xe573654d54463b20d8a])) (.tip ([0xd574854d94393b18d8a]))) (.tip ([0xd973954d54483b18d8a])))
    (.fork (.fork (.tip ([0x11973554e54483ad8d8a])) (.tip ([0x12173954d54363b18d8a]))) (.tip
    ([0xd974854d54393b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0x11973554e54483ad8d8a]))
    (.tip ([0xd974854d54463ae4d8a]))) (.tip ([0xd574854e54463ad8d8a]))) (.fork (.fork (.tip
    ([0x12173954d54463ad8d8a])) (.tip ([0x11973954d54483ad8d8a]))) (.tip
    ([0xd973954d54483b18d8a])))) (.fork (.fork (.fork (.tip ([0xd574654e54483ad8d8a])) (.tip
    ([0xd974654d54483ae4d8a]))) (.tip ([0xd574654e54483ad8d8a]))) (.fork (.tip
    ([0xd574854e54363b18d8a])) (.tip ([0xd573955214463ad8d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xd573955194483ad8d8a])) (.tip ([0xd973954d54463b20d8a]))) (.tip
    ([0xd573955214363b18d8a]))) (.fork (.fork (.tip ([0xd574854e54463ad8d8a])) (.tip
    ([0xd973954d54483b18d8a]))) (.tip ([0x12173554e54463ad8d8a])))) (.fork (.fork (.fork (.tip
    ([0xd973954d54483b18d8a])) (.tip ([0xd974854e54353b18d8a]))) (.tip ([0xd573955194483ad8d8a])))
    (.fork (.fork (.tip ([0xd573954d94463b20d8a])) (.tip ([0xd573955214363b18d8a]))) (.tip
    ([0xd974854e54353b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xd574854e54463ad8d8a])) (.tip
    ([0xd973554e54483b18d8a]))) (.tip ([0x11974854e54353ad8d8a]))) (.fork (.fork (.tip
    ([0xd973554e54483b18d8a])) (.tip ([0xe573654d54483b18d8a]))) (.tip ([0xd974854d54393b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xd573955214463ad8d8a])) (.tip ([0xd574854e54363b18d8a]))) (.tip
    ([0xd574654e54483ad8d8a]))) (.fork (.tip ([0xd574654d94483ae4d8a])) (.tip
    ([0xd973954d54463b20d8a])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd974855194393ad4d8a])) (.tip ([0xd574854e54463ad8d8a]))) (.tip ([0xe574854d54463ad8d8a])))
    (.fork (.fork (.tip ([0xd973955194483ad4d8a])) (.tip ([0x12173954d54363b18d8a]))) (.tip
    ([0xe574854d54363b18d8a])))) (.fork (.fork (.fork (.tip ([0xd573955214463ad8d8a])) (.tip
    ([0xd573955214463ad8d8a]))) (.tip ([0xd974654d54483ae4d8a]))) (.fork (.fork (.tip
    ([0x11973554e54483ad8d8a])) (.tip ([0xd973554e54483b18d8a]))) (.tip
    ([0x12173954d54463ad8d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xd974855194393ad4d8a]))
    (.tip ([0xe573654d54463b20d8a]))) (.tip ([0xd574854e54463ad8d8a]))) (.fork (.fork (.tip
    ([0x11973954d54483ad8d8a])) (.tip ([0xd974654d54483ae4d8a]))) (.tip ([0xd973955214353b18d8a]))))
    (.fork (.fork (.fork (.tip ([0x11973554e54483ad8d8a])) (.tip ([0xd573954d94483b18d8a]))) (.tip
    ([0xd973554e54483b18d8a]))) (.fork (.tip ([0xe574854d54363b18d8a])) (.tip
    ([0xd574854e54463ad8d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd574854e54463ad8d8a])) (.tip ([0xd973954d54463b20d8a]))) (.tip ([0xe574654d54483ad8d8a])))
    (.fork (.fork (.tip ([0xd973955214353b18d8a])) (.tip ([0xd573955214363b18d8a]))) (.tip
    ([0xd973955194483ad4d8a])))) (.fork (.fork (.fork (.tip ([0xd973554e54463b20d8a])) (.tip
    ([0xd574854e54363b18d8a]))) (.tip ([0xd973554e54483b18d8a]))) (.fork (.fork (.tip
    ([0xd574854d94393b18d8a])) (.tip ([0xd574854e54363b18d8a]))) (.tip
    ([0x12173554e54363b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0x12173554e54463ad8d8a]))
    (.tip ([0xd974854e54353b18d8a]))) (.tip ([0x12173554e54363b18d8a]))) (.fork (.fork (.tip
    ([0x11973954d54483ad8d8a])) (.tip ([0xd973954d54483b18d8a]))) (.tip
    ([0x11973954d54483ad8d8a])))) (.fork (.fork (.fork (.tip ([0xd574854e54463ad8d8a])) (.tip
    ([0xe573654d54483b18d8a]))) (.tip ([0x11973954d54483ad8d8a]))) (.fork (.tip
    ([0xd974854d54463ae4d8a])) (.tip ([0xd974854d54463ae4d8a]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xd574654e54483ad8d8a])) (.tip ([0x12173554e54463ad8d8a]))) (.tip
    ([0x12173954d54463ad8d8a]))) (.fork (.fork (.tip ([0xd974854e54463ad4d8a])) (.tip
    ([0xd573654e54483b18d8a]))) (.tip ([0xd573955194483ad8d8a])))) (.fork (.fork (.fork (.tip
    ([0xd974854e54463ad4d8a])) (.tip ([0xe573654d54483b18d8a]))) (.tip ([0xd973954d54483b18d8a])))
    (.fork (.fork (.tip ([0xd573654e54483b18d8a])) (.tip ([0xd573955214363b18d8a]))) (.tip
    ([0xd974854e54353b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0x12173554e54463ad8d8a]))
    (.tip ([0xd973554e54463b20d8a]))) (.tip ([0xd574854e54463ad8d8a]))) (.fork (.fork (.tip
    ([0xd573955214463ad8d8a])) (.tip ([0x11973554e54483ad8d8a]))) (.tip ([0xd573955194483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xd574854e54463ad8d8a])) (.tip ([0xd573654e54483b18d8a]))) (.tip
    ([0x11973554e54483ad8d8a]))) (.fork (.tip ([0x12173954d54363b18d8a])) (.tip
    ([0x12173954d54463ad8d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11974854e54353ad8d8a])) (.tip ([0xd573954d94463b20d8a]))) (.tip ([0xd574854e54463ad8d8a])))
    (.fork (.fork (.tip ([0x11974854d54393ad8d8a])) (.tip ([0xd973554e54483b18d8a]))) (.tip
    ([0xd574854e54463ad8d8a])))) (.fork (.fork (.fork (.tip ([0x11974854e54353ad8d8a])) (.tip
    ([0xd973554e54483b18d8a]))) (.tip ([0xd574654e54483ad8d8a]))) (.fork (.fork (.tip
    ([0xe574854d54463ad8d8a])) (.tip ([0x12173954d54363b18d8a]))) (.tip
    ([0xd573955214363b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xd974854e54353b18d8a])) (.tip
    ([0xd973954d54483b18d8a]))) (.tip ([0xd574654d94483ae4d8a]))) (.fork (.fork (.tip
    ([0xd573654e54463b20d8a])) (.tip ([0xd573954d94483b18d8a]))) (.tip ([0xd974854d54393b18d8a]))))
    (.fork (.fork (.fork (.tip ([0x12173554e54463ad8d8a])) (.tip ([0x12173954d54363b18d8a]))) (.tip
    ([0xe574854d54463ad8d8a]))) (.fork (.tip ([0xd974654e54483ad4d8a])) (.tip
    ([0xd573654e54463b20d8a]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd574855194393ad8d8a])) (.tip ([0xd973954d54463b20d8a]))) (.tip ([0xd574854e54463ad8d8a])))
    (.fork (.fork (.tip ([0xd973554e54463b20d8a])) (.tip ([0x12173554e54363b18d8a]))) (.tip
    ([0xd974854e54353b18d8a])))) (.fork (.fork (.fork (.tip ([0xd574854e54463ad8d8a])) (.tip
    ([0x12173954d54463ad8d8a]))) (.tip ([0xd974654d54483ae4d8a]))) (.fork (.fork (.tip
    ([0x11973554e54483ad8d8a])) (.tip ([0xd573954d94483b18d8a]))) (.tip
    ([0xd573955194483ad8d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xd574855194393ad8d8a])) (.tip
    ([0xd573654e54463b20d8a]))) (.tip ([0xe574854d54463ad8d8a]))) (.fork (.fork (.tip
    ([0x11973954d54483ad8d8a])) (.tip ([0xd973554e54483b18d8a]))) (.tip ([0xd974854e54353b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xd574654e54483ad8d8a])) (.tip ([0xd973954d54483b18d8a]))) (.tip
    ([0x11973554e54483ad8d8a]))) (.fork (.tip ([0xd974854e54463ad4d8a])) (.tip
    ([0xd573954d94463b20d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11974854e54353ad8d8a])) (.tip ([0xd973954d54463b20d8a]))) (.tip ([0xd974654e54483ad4d8a])))
    (.fork (.fork (.tip ([0xd573955214463ad8d8a])) (.tip ([0xd574854e54363b18d8a]))) (.tip
    ([0xd973955194483ad4d8a])))) (.fork (.fork (.fork (.tip ([0xd573654e54463b20d8a])) (.tip
    ([0xd973954d54463b20d8a]))) (.tip ([0xd573654e54483b18d8a]))) (.fork (.fork (.tip
    ([0xd973954d54463b20d8a])) (.tip ([0x12173554e54363b18d8a]))) (.tip
    ([0xd973554e54483b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0x11973955214353ad8d8a]))
    (.tip ([0x12173554e54363b18d8a]))) (.tip ([0x12173554e54463ad8d8a]))) (.fork (.fork (.tip
    ([0x11973954d54483ad8d8a])) (.tip ([0xd973954d54483b18d8a]))) (.tip ([0xd573955194483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xd573654e54463b20d8a])) (.tip ([0xe573654d54483b18d8a]))) (.tip
    ([0xd973955194483ad4d8a]))) (.fork (.tip ([0xd574854d94463ae4d8a])) (.tip
    ([0xd574854d94463ae4d8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd573955214463ad8d8a])) (.tip ([0x12173954d54463ad8d8a]))) (.tip ([0xd574854e54463ad8d8a])))
    (.fork (.fork (.tip ([0xd974854d54393b18d8a])) (.tip ([0xe573654d54483b18d8a]))) (.tip
    ([0x11973554e54483ad8d8a])))) (.fork (.fork (.fork (.tip ([0xe573654d54463b20d8a])) (.tip
    ([0xd973954d54483b18d8a]))) (.tip ([0xd973954d54483b18d8a]))) (.fork (.fork (.tip
    ([0xd574654e54483ad8d8a])) (.tip ([0x12173954d54363b18d8a]))) (.tip
    ([0xd574854d94393b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0x11973554e54483ad8d8a]))
    (.tip ([0xd974854d54463ae4d8a]))) (.tip ([0xd574854e54463ad8d8a]))) (.fork (.fork (.tip
    ([0xd973954d54463b20d8a])) (.tip ([0x11973554e54483ad8d8a]))) (.tip
    ([0x11973954d54483ad8d8a])))) (.fork (.fork (.fork (.tip ([0xd574854e54463ad8d8a])) (.tip
    ([0xd573954d94483b18d8a]))) (.tip ([0xd974654e54483ad4d8a]))) (.fork (.tip
    ([0xd974854e54353b18d8a])) (.tip ([0xd973955214463ad4d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xd573955194483ad8d8a])) (.tip ([0xd973954d54463b20d8a]))) (.tip
    ([0xd574854e54363b18d8a]))) (.fork (.fork (.tip ([0xd974854e54353b18d8a])) (.tip
    ([0xd573654e54483b18d8a]))) (.tip ([0x12173554e54463ad8d8a])))) (.fork (.fork (.fork (.tip
    ([0xd574854e54463ad8d8a])) (.tip ([0xd973954d54483b18d8a]))) (.tip ([0xd973955194483ad4d8a])))
    (.fork (.fork (.tip ([0xd974854e54463ad4d8a])) (.tip ([0xd573954d94483b18d8a]))) (.tip
    ([0x12173954d54363b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0x11974854e54353ad8d8a]))
    (.tip ([0xd973554e54483b18d8a]))) (.tip ([0xd574654d94483ae4d8a]))) (.fork (.fork (.tip
    ([0x12173554e54463ad8d8a])) (.tip ([0xd573654e54483b18d8a]))) (.tip ([0xd574854d94393b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xd973955214463ad4d8a])) (.tip ([0xd574854e54363b18d8a]))) (.tip
    ([0xd574654e54483ad8d8a]))) (.fork (.tip ([0xd573954d94483b18d8a])) (.tip
    ([0xd573654e54463b20d8a])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd973955214463ad4d8a])) (.tip ([0xe574854d54463ad8d8a]))) (.tip ([0xd974854d54463ae4d8a])))
    (.fork (.fork (.tip ([0xd974854d54393b18d8a])) (.tip ([0xe573654d54483b18d8a]))) (.tip
    ([0x12173554e54363b18d8a])))) (.fork (.fork (.fork (.tip ([0x12173954d54463ad8d8a])) (.tip
    ([0x12173554e54463ad8d8a]))) (.tip ([0xd574654d94483ae4d8a]))) (.fork (.fork (.tip
    ([0xd973554e54483b18d8a])) (.tip ([0xd573654e54483b18d8a]))) (.tip ([0xd573955214463ad8d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0x11974854e54353ad8d8a])) (.tip ([0xd973954d54483b18d8a])))
    (.tip ([0xd574854e54463ad8d8a]))) (.fork (.fork (.tip ([0xd574654e54483ad8d8a])) (.tip
    ([0xd973954d54483b18d8a]))) (.tip ([0x12173554e54363b18d8a])))) (.fork (.fork (.fork (.tip
    ([0xe574654d54483ad8d8a])) (.tip ([0xd573954d94483b18d8a]))) (.tip ([0xd574654e54483ad8d8a])))
    (.fork (.tip ([0xd574854e54363b18d8a])) (.tip ([0xd974854e54463ad4d8a])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x11973954d54483ad8d8a])) (.tip ([0xe573654d54463b20d8a]))) (.tip
    ([0xe574654d54483ad8d8a]))) (.fork (.fork (.tip ([0x11973955214353ad8d8a])) (.tip
    ([0xd573955214363b18d8a]))) (.tip ([0xd574854e54463ad8d8a])))) (.fork (.fork (.fork (.tip
    ([0xd574854e54363b18d8a])) (.tip ([0xd974654d54483ae4d8a]))) (.tip ([0xd574654e54483ad8d8a])))
    (.fork (.fork (.tip ([0xd973554e54483b18d8a])) (.tip ([0x12173554e54363b18d8a]))) (.tip
    ([0xd574854e54363b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0x12173554e54363b18d8a]))
    (.tip ([0xd973955214353b18d8a]))) (.tip ([0xd574854e54463ad8d8a]))) (.fork (.fork (.tip
    ([0xd973954d54483b18d8a])) (.tip ([0xd573954d94483b18d8a]))) (.tip ([0x12173954d54463ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xd573955214463ad8d8a])) (.tip ([0xd574854e54363b18d8a]))) (.tip
    ([0x11973554e54483ad8d8a]))) (.fork (.tip ([0xd974854d54463ae4d8a])) (.tip
    ([0xd573954d94463b20d8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd574854e54363b18d8a])) (.tip ([0xd573955214463ad8d8a]))) (.tip ([0xd573955214463ad8d8a])))
    (.fork (.fork (.tip ([0xd974654e54483ad4d8a])) (.tip ([0xd573654e54483b18d8a]))) (.tip
    ([0x12173954d54363b18d8a])))) (.fork (.fork (.fork (.tip ([0xd573955214463ad8d8a])) (.tip
    ([0xd974854d54463ae4d8a]))) (.tip ([0xd574654e54483ad8d8a]))) (.fork (.fork (.tip
    ([0xd973954d54483b18d8a])) (.tip ([0x12173554e54363b18d8a]))) (.tip
    ([0xd573954d94483b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0x12173954d54463ad8d8a]))
    (.tip ([0xe574854d54463ad8d8a]))) (.tip ([0xd574854e54463ad8d8a]))) (.fork (.fork (.tip
    ([0x12173954d54463ad8d8a])) (.tip ([0xe574654d54483ad8d8a]))) (.tip ([0xd573955194483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xd574854e54363b18d8a])) (.tip ([0xd573654e54483b18d8a]))) (.tip
    ([0xd574654e54483ad8d8a]))) (.fork (.tip ([0x12173954d54363b18d8a])) (.tip
    ([0xd574854e54463ad8d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11974854d54393ad8d8a])) (.tip ([0xd973954d54463b20d8a]))) (.tip ([0xd974854e54463ad4d8a])))
    (.fork (.fork (.tip ([0xd974854d54393b18d8a])) (.tip ([0xd573654e54483b18d8a]))) (.tip
    ([0x12173954d54463ad8d8a])))) (.fork (.fork (.fork (.tip ([0x11973954d54483ad8d8a])) (.tip
    ([0xd574854d94393b18d8a]))) (.tip ([0xd573955194483ad8d8a]))) (.fork (.tip
    ([0xd574854e54463ad8d8a])) (.tip ([0xd973955214353b18d8a]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xd573955214363b18d8a])) (.tip ([0xd573954d94483b18d8a]))) (.tip ([0xd573954d94483b18d8a])))
    (.fork (.fork (.tip ([0x11973954d54483ad8d8a])) (.tip ([0xd573954d94483b18d8a]))) (.tip
    ([0xd973954d54483b18d8a])))) (.fork (.fork (.fork (.tip ([0xd973554e54463b20d8a])) (.tip
    ([0xd573955214363b18d8a]))) (.tip ([0x12173554e54463ad8d8a]))) (.fork (.tip
    ([0xd573654e54483b18d8a])) (.tip ([0xd973554e54463b20d8a]))))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x12173554e54463ad8d8a])) (.tip ([0xd974854d54393b18d8a]))) (.fork (.tip
    ([0xd974854e54353b18d8a])) (.tip ([0x11973954d54483ad8d8a])))) (.fork (.fork (.tip
    ([0xd974654d54483ae4d8a])) (.tip ([0xd574854e54363b18d8a]))) (.fork (.tip
    ([0xd974654d54483ae4d8a])) (.tip ([0x12173954d54363b18d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd973955214353b18d8a])) (.tip ([0xd574854e54463ad8d8a]))) (.fork (.tip
    ([0xd973954d54483b18d8a])) (.tip ([0xd974854d54393b18d8a])))) (.fork (.fork (.tip
    ([0xd974854e54353b18d8a])) (.tip ([0xd574854e54363b18d8a]))) (.tip
    ([0x12173554e54363b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xd973955214463ad4d8a]))
    (.tip ([0xe573654d54483b18d8a]))) (.fork (.tip ([0xd974854d54393b18d8a])) (.tip
    ([0xd574854e54363b18d8a])))) (.fork (.fork (.tip ([0xe574854d54363b18d8a])) (.tip
    ([0xe574854d54463ad8d8a]))) (.fork (.tip ([0xd573654e54463b20d8a])) (.tip
    ([0xd573955214363b18d8a]))))) (.fork (.fork (.fork (.tip ([0xd973554e54483b18d8a])) (.tip
    ([0xd574854d94463ae4d8a]))) (.fork (.tip ([0x11974854e54353ad8d8a])) (.tip
    ([0xd973954d54483b18d8a])))) (.fork (.fork (.tip ([0x11973954d54483ad8d8a])) (.tip
    ([0xe574854d54363b18d8a]))) (.tip ([0x12173954d54363b18d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xd573954d94483b18d8a])) (.tip ([0xd974654d54483ae4d8a]))) (.fork (.tip
    ([0xe574654d54483ad8d8a])) (.tip ([0xe573654d54483b18d8a])))) (.fork (.fork (.tip
    ([0xd574854e54463ad8d8a])) (.tip ([0xd574854e54463ad8d8a]))) (.fork (.tip
    ([0xd574854d94393b18d8a])) (.tip ([0x12173954d54463ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd973954d54483b18d8a])) (.tip ([0xe574854d54363b18d8a]))) (.fork (.tip
    ([0xd573955214363b18d8a])) (.tip ([0xd573654e54463b20d8a])))) (.fork (.fork (.tip
    ([0xd973554e54483b18d8a])) (.tip ([0xe573654d54483b18d8a]))) (.tip ([0xd973954d54483b18d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xd974854e54353b18d8a])) (.tip ([0xd973954d54463b20d8a])))
    (.fork (.tip ([0xd574654e54483ad8d8a])) (.tip ([0xd573955214463ad8d8a])))) (.fork (.fork (.tip
    ([0xd974854e54353b18d8a])) (.tip ([0xd973554e54483b18d8a]))) (.tip ([0xd574654e54483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xd574854e54463ad8d8a])) (.tip ([0x11974854e54353ad8d8a]))) (.fork
    (.tip ([0xd574854d94393b18d8a])) (.tip ([0xd573654e54483b18d8a])))) (.fork (.fork (.tip
    ([0xd573955214463ad8d8a])) (.tip ([0x11973955214353ad8d8a]))) (.tip
    ([0xd574654d94483ae4d8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd973955194483ad4d8a])) (.tip ([0xd573955214363b18d8a]))) (.fork (.tip
    ([0xd573955214363b18d8a])) (.tip ([0x12173554e54463ad8d8a])))) (.fork (.fork (.tip
    ([0xd574654e54483ad8d8a])) (.tip ([0xd573954d94483b18d8a]))) (.fork (.tip
    ([0xd574654e54483ad8d8a])) (.tip ([0xd573654e54483b18d8a]))))) (.fork (.fork (.fork (.tip
    ([0x12173554e54363b18d8a])) (.tip ([0x12173954d54363b18d8a]))) (.fork (.tip
    ([0xd974854d54463ae4d8a])) (.tip ([0xd574854e54363b18d8a])))) (.fork (.fork (.tip
    ([0xd974854e54463ad4d8a])) (.tip ([0xd974854e54353b18d8a]))) (.tip ([0xe574854d54363b18d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0x12173554e54463ad8d8a])) (.tip ([0xe574854d54463ad8d8a])))
    (.fork (.tip ([0xd573954d94483b18d8a])) (.tip ([0xd973954d54483b18d8a])))) (.fork (.fork (.tip
    ([0xd573955214363b18d8a])) (.tip ([0xd573955214463ad8d8a]))) (.tip ([0xd973954d54483b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xd973554e54463b20d8a])) (.tip ([0xe574854d54363b18d8a]))) (.fork
    (.tip ([0xd573955214463ad8d8a])) (.tip ([0xd973954d54463b20d8a])))) (.fork (.fork (.tip
    ([0xd574654e54483ad8d8a])) (.tip ([0xd574654e54483ad8d8a]))) (.tip
    ([0xd573955214463ad8d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x12173554e54463ad8d8a])) (.tip ([0xd973954d54463b20d8a]))) (.fork (.tip
    ([0x12173954d54463ad8d8a])) (.tip ([0xd973554e54483b18d8a])))) (.fork (.fork (.tip
    ([0xd973954d54463b20d8a])) (.tip ([0x12173554e54363b18d8a]))) (.fork (.tip
    ([0x11973554e54483ad8d8a])) (.tip ([0x12173954d54463ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd973954d54483b18d8a])) (.tip ([0xd973954d54483b18d8a]))) (.fork (.tip
    ([0xd973954d54463b20d8a])) (.tip ([0xd574855194393ad8d8a])))) (.fork (.fork (.tip
    ([0x12173954d54363b18d8a])) (.tip ([0x12173554e54363b18d8a]))) (.tip
    ([0xd573954d94463b20d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0x11974854d54393ad8d8a]))
    (.tip ([0x11973554e54483ad8d8a]))) (.fork (.tip ([0xd574854d94393b18d8a])) (.tip
    ([0xd574854e54463ad8d8a])))) (.fork (.fork (.tip ([0xd573654e54483b18d8a])) (.tip
    ([0xd973955194483ad4d8a]))) (.tip ([0xe573654d54463b20d8a])))) (.fork (.fork (.fork (.tip
    ([0xd574654d94483ae4d8a])) (.tip ([0x12173554e54463ad8d8a]))) (.fork (.tip
    ([0x12173954d54363b18d8a])) (.tip ([0xd573955214463ad8d8a])))) (.fork (.fork (.tip
    ([0xd573954d94483b18d8a])) (.tip ([0xd573955214463ad8d8a]))) (.tip
    ([0xd573954d94483b18d8a])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd974855194393ad4d8a])) (.tip ([0xd574854e54363b18d8a]))) (.fork (.tip
    ([0x12173554e54363b18d8a])) (.tip ([0xd973954d54483b18d8a])))) (.fork (.fork (.tip
    ([0xd573955214363b18d8a])) (.tip ([0xd573955194483ad8d8a]))) (.fork (.tip
    ([0xe574854d54363b18d8a])) (.tip ([0xd973954d54483b18d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd574854d94393b18d8a])) (.tip ([0xd973954d54483b18d8a]))) (.fork (.tip
    ([0xd573955214463ad8d8a])) (.tip ([0xd573654e54483b18d8a])))) (.fork (.fork (.tip
    ([0xd973554e54483b18d8a])) (.tip ([0xd573954d94463b20d8a]))) (.tip ([0xd973554e54463b20d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xd574854e54463ad8d8a])) (.tip ([0xd573654e54463b20d8a])))
    (.fork (.tip ([0xd573955214363b18d8a])) (.tip ([0x11973554e54483ad8d8a])))) (.fork (.fork (.tip
    ([0xd974854e54463ad4d8a])) (.tip ([0xd573955194483ad8d8a]))) (.fork (.tip
    ([0xd973954d54483b18d8a])) (.tip ([0xd574654e54483ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0x11973554e54483ad8d8a])) (.tip ([0xe574854d54463ad8d8a]))) (.fork (.tip
    ([0xe574854d54363b18d8a])) (.tip ([0xd973954d54483b18d8a])))) (.fork (.fork (.tip
    ([0xd974654e54483ad4d8a])) (.tip ([0xd573654e54483b18d8a]))) (.tip
    ([0xd973954d54483b18d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd574855194393ad8d8a])) (.tip ([0xd574654e54483ad8d8a]))) (.fork (.tip
    ([0xd973955194483ad4d8a])) (.tip ([0xd574854e54463ad8d8a])))) (.fork (.fork (.tip
    ([0xd573955214363b18d8a])) (.tip ([0xd573954d94483b18d8a]))) (.fork (.tip
    ([0xd574854e54463ad8d8a])) (.tip ([0xd574854e54463ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0x12173554e54363b18d8a])) (.tip ([0x11973954d54483ad8d8a]))) (.fork (.tip
    ([0xd574854d94463ae4d8a])) (.tip ([0x11973955214353ad8d8a])))) (.fork (.fork (.tip
    ([0xd573954d94483b18d8a])) (.tip ([0xe574854d54363b18d8a]))) (.tip ([0xd573954d94483b18d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xd973554e54463b20d8a])) (.tip ([0xd573955194483ad8d8a])))
    (.fork (.tip ([0x12173954d54463ad8d8a])) (.tip ([0xd573654e54463b20d8a])))) (.fork (.fork (.tip
    ([0xd574654d94483ae4d8a])) (.tip ([0x12173554e54463ad8d8a]))) (.tip
    ([0x12173954d54463ad8d8a])))) (.fork (.fork (.fork (.tip ([0x11973554e54483ad8d8a])) (.tip
    ([0xd574654e54483ad8d8a]))) (.fork (.tip ([0xd974854e54463ad4d8a])) (.tip
    ([0x12173554e54363b18d8a])))) (.fork (.fork (.tip ([0xd973954d54463b20d8a])) (.tip
    ([0x11973554e54483ad8d8a]))) (.tip ([0xe574654d54483ad8d8a]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xd574855194393ad8d8a])) (.tip ([0xd974854e54353b18d8a]))) (.fork (.tip
    ([0xd973554e54483b18d8a])) (.tip ([0xe574854d54363b18d8a])))) (.fork (.fork (.tip
    ([0xd574854e54363b18d8a])) (.tip ([0x11973554e54483ad8d8a]))) (.fork (.tip
    ([0xd573654e54463b20d8a])) (.tip ([0xd973954d54463b20d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd574854d94393b18d8a])) (.tip ([0xd973554e54483b18d8a]))) (.fork (.tip
    ([0xd574654e54483ad8d8a])) (.tip ([0x12173554e54363b18d8a])))) (.fork (.fork (.tip
    ([0xd973955214353b18d8a])) (.tip ([0xd973955214353b18d8a]))) (.tip ([0xd974654e54483ad4d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xe573654d54463b20d8a])) (.tip ([0xd974654e54483ad4d8a])))
    (.fork (.tip ([0xd573955214363b18d8a])) (.tip ([0xe574654d54483ad8d8a])))) (.fork (.fork (.tip
    ([0xd974854d54463ae4d8a])) (.tip ([0x11974854e54353ad8d8a]))) (.tip ([0xd573955214363b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xd573954d94483b18d8a])) (.tip ([0x11974854d54393ad8d8a]))) (.fork
    (.tip ([0xd973554e54483b18d8a])) (.tip ([0xd574854e54463ad8d8a])))) (.fork (.fork (.tip
    ([0x11974854d54393ad8d8a])) (.tip ([0xd574854e54463ad8d8a]))) (.tip
    ([0xd573954d94483b18d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11973554e54483ad8d8a])) (.tip ([0xd973954d54483b18d8a]))) (.fork (.tip
    ([0xd973954d54483b18d8a])) (.tip ([0xd973954d54483b18d8a])))) (.fork (.fork (.tip
    ([0xd973554e54483b18d8a])) (.tip ([0x12173554e54463ad8d8a]))) (.fork (.tip
    ([0xd973954d54463b20d8a])) (.tip ([0xd574654e54483ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd973955214463ad4d8a])) (.tip ([0xd974854e54353b18d8a]))) (.fork (.tip
    ([0xd973954d54463b20d8a])) (.tip ([0xd573955214463ad8d8a])))) (.fork (.fork (.tip
    ([0xd573955194483ad8d8a])) (.tip ([0x12173954d54363b18d8a]))) (.tip
    ([0xd974654d54483ae4d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xd973955214353b18d8a])) (.tip
    ([0x11974854d54393ad8d8a]))) (.fork (.tip ([0x12173554e54463ad8d8a])) (.tip
    ([0xd573954d94463b20d8a])))) (.fork (.fork (.tip ([0xd974855194393ad4d8a])) (.tip
    ([0x12173954d54463ad8d8a]))) (.tip ([0xd573654e54483b18d8a])))) (.fork (.fork (.fork (.tip
    ([0x11973955214353ad8d8a])) (.tip ([0xd573654e54463b20d8a]))) (.fork (.tip
    ([0xe573654d54483b18d8a])) (.tip ([0xd574654e54483ad8d8a])))) (.fork (.fork (.tip
    ([0xd974854d54393b18d8a])) (.tip ([0xe573654d54483b18d8a]))) (.tip
    ([0xd973554e54463b20d8a]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd574654e54483ad8d8a])) (.tip ([0xd973554e54483b18d8a]))) (.fork (.tip
    ([0xd973954d54483b18d8a])) (.tip ([0xd973954d54483b18d8a])))) (.fork (.fork (.tip
    ([0xd573955214363b18d8a])) (.tip ([0xd573654e54463b20d8a]))) (.fork (.tip
    ([0xd574854e54463ad8d8a])) (.tip ([0xd973954d54483b18d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd974854d54463ae4d8a])) (.tip ([0xd574654e54483ad8d8a]))) (.fork (.tip
    ([0xd574855194393ad8d8a])) (.tip ([0x11974854d54393ad8d8a])))) (.fork (.fork (.tip
    ([0xd573955214463ad8d8a])) (.tip ([0xd573654e54483b18d8a]))) (.tip ([0xd574854e54363b18d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xd573955194483ad8d8a])) (.tip ([0xd973554e54483b18d8a])))
    (.fork (.tip ([0x11973554e54483ad8d8a])) (.tip ([0xe574854d54463ad8d8a])))) (.fork (.fork (.tip
    ([0xd974854e54353b18d8a])) (.tip ([0x12173954d54463ad8d8a]))) (.fork (.tip
    ([0xe573654d54483b18d8a])) (.tip ([0xd573955214463ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd574854e54463ad8d8a])) (.tip ([0xd973554e54463b20d8a]))) (.fork (.tip
    ([0xd573955214463ad8d8a])) (.tip ([0x11974854e54353ad8d8a])))) (.fork (.fork (.tip
    ([0xd573954d94483b18d8a])) (.tip ([0xd974854e54463ad4d8a]))) (.tip
    ([0xe573654d54483b18d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd974854e54463ad4d8a])) (.tip ([0xd573954d94483b18d8a]))) (.fork (.tip
    ([0xd574654e54483ad8d8a])) (.tip ([0x12173554e54363b18d8a])))) (.fork (.fork (.tip
    ([0xe574854d54363b18d8a])) (.tip ([0xd973554e54483b18d8a]))) (.fork (.tip
    ([0xd573955194483ad8d8a])) (.tip ([0xd574854e54463ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd974854e54463ad4d8a])) (.tip ([0xd974854d54393b18d8a]))) (.fork (.tip
    ([0xd973554e54483b18d8a])) (.tip ([0xd973954d54483b18d8a])))) (.fork (.fork (.tip
    ([0x12173954d54363b18d8a])) (.tip ([0xd973955214463ad4d8a]))) (.tip
    ([0xd974654d54483ae4d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0x11974854d54393ad8d8a]))
    (.tip ([0xd573954d94483b18d8a]))) (.fork (.tip ([0x11973554e54483ad8d8a])) (.tip
    ([0xd574854e54363b18d8a])))) (.fork (.fork (.tip ([0xd574654d94483ae4d8a])) (.tip
    ([0xe574854d54363b18d8a]))) (.tip ([0x12173954d54463ad8d8a])))) (.fork (.fork (.fork (.tip
    ([0xd974854e54463ad4d8a])) (.tip ([0xd573954d94463b20d8a]))) (.fork (.tip
    ([0xd974854e54463ad4d8a])) (.tip ([0xd573955214363b18d8a])))) (.fork (.fork (.tip
    ([0xd973954d54483b18d8a])) (.tip ([0x11974854e54353ad8d8a]))) (.tip
    ([0x12173554e54463ad8d8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd973955194483ad4d8a])) (.tip ([0x11973954d54483ad8d8a]))) (.fork (.tip
    ([0xd574854e54463ad8d8a])) (.tip ([0xd574854e54463ad8d8a])))) (.fork (.fork (.tip
    ([0xd574854e54363b18d8a])) (.tip ([0x12173554e54463ad8d8a]))) (.fork (.tip
    ([0xd573955214463ad8d8a])) (.tip ([0x11973954d54483ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd973554e54483b18d8a])) (.tip ([0xd973554e54483b18d8a]))) (.fork (.tip
    ([0xd573955214463ad8d8a])) (.tip ([0x12173954d54363b18d8a])))) (.fork (.fork (.tip
    ([0x12173554e54363b18d8a])) (.tip ([0xd574854e54463ad8d8a]))) (.tip
    ([0x12173954d54363b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xd974654e54483ad4d8a]))
    (.tip ([0x11973954d54483ad8d8a]))) (.fork (.tip ([0x12173954d54463ad8d8a])) (.tip
    ([0xd573654e54483b18d8a])))) (.fork (.fork (.tip ([0xd974854d54463ae4d8a])) (.tip
    ([0xd574854e54363b18d8a]))) (.tip ([0x11974854e54353ad8d8a])))) (.fork (.fork (.fork (.tip
    ([0xd973955214353b18d8a])) (.tip ([0xd973554e54483b18d8a]))) (.fork (.tip
    ([0xd574854e54363b18d8a])) (.tip ([0x12173554e54363b18d8a])))) (.fork (.fork (.tip
    ([0xd573955214463ad8d8a])) (.tip ([0xd573955214463ad8d8a]))) (.tip
    ([0xd974854e54353b18d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd973955214463ad4d8a])) (.tip ([0xd973954d54483b18d8a]))) (.fork (.tip
    ([0x11974854d54393ad8d8a])) (.tip ([0xd573954d94483b18d8a])))) (.fork (.fork (.tip
    ([0xd973554e54483b18d8a])) (.tip ([0xd573954d94483b18d8a]))) (.fork (.tip
    ([0x11973554e54483ad8d8a])) (.tip ([0xd574854e54463ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd574854d94393b18d8a])) (.tip ([0xd974854e54353b18d8a]))) (.fork (.tip
    ([0xd573654e54483b18d8a])) (.tip ([0xd574854e54363b18d8a])))) (.fork (.fork (.tip
    ([0xd574854d94393b18d8a])) (.tip ([0xd573955194483ad8d8a]))) (.tip ([0xd973954d54463b20d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xd574854e54463ad8d8a])) (.tip ([0xd974854e54353b18d8a])))
    (.fork (.tip ([0xd973554e54483b18d8a])) (.tip ([0xd574854e54463ad8d8a])))) (.fork (.fork (.tip
    ([0x11973554e54483ad8d8a])) (.tip ([0xd573955194483ad8d8a]))) (.tip ([0xd974854d54393b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xd574854d94393b18d8a])) (.tip ([0xd974854d54393b18d8a]))) (.fork
    (.tip ([0xd573954d94463b20d8a])) (.tip ([0xd574854e54463ad8d8a])))) (.fork (.fork (.tip
    ([0xd574854d94463ae4d8a])) (.tip ([0xd973554e54483b18d8a]))) (.tip
    ([0xd573954d94483b18d8a])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd973955194483ad4d8a])) (.tip ([0xd973954d54483b18d8a]))) (.fork (.tip
    ([0xd573955194483ad8d8a])) (.tip ([0xd974654e54483ad4d8a])))) (.fork (.fork (.tip
    ([0xd574654e54483ad8d8a])) (.tip ([0xd574854d94393b18d8a]))) (.fork (.tip
    ([0xd974854d54463ae4d8a])) (.tip ([0x12173954d54463ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd574654e54483ad8d8a])) (.tip ([0xd574854e54363b18d8a]))) (.fork (.tip
    ([0xd574854d94463ae4d8a])) (.tip ([0xd574854e54463ad8d8a])))) (.fork (.fork (.tip
    ([0xd974854e54463ad4d8a])) (.tip ([0xe574854d54463ad8d8a]))) (.tip
    ([0x11973954d54483ad8d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xd974654e54483ad4d8a]))
    (.tip ([0x12173954d54463ad8d8a]))) (.fork (.tip ([0xd573954d94463b20d8a])) (.tip
    ([0xd974854d54393b18d8a])))) (.fork (.fork (.tip ([0xd974654e54483ad4d8a])) (.tip
    ([0xd574854e54463ad8d8a]))) (.tip ([0xd573654e54483b18d8a])))) (.fork (.fork (.fork (.tip
    ([0xd573654e54463b20d8a])) (.tip ([0xd973954d54483b18d8a]))) (.fork (.tip
    ([0x11973954d54483ad8d8a])) (.tip ([0xd573955214363b18d8a])))) (.fork (.fork (.tip
    ([0xd574854e54463ad8d8a])) (.tip ([0xd574654e54483ad8d8a]))) (.tip
    ([0xd573955194483ad8d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd973954d54483b18d8a])) (.tip ([0x12173954d54463ad8d8a]))) (.fork (.tip
    ([0xd573954d94463b20d8a])) (.tip ([0xd973554e54483b18d8a])))) (.fork (.fork (.tip
    ([0xd973954d54483b18d8a])) (.tip ([0x12173954d54363b18d8a]))) (.fork (.tip
    ([0xd574654e54483ad8d8a])) (.tip ([0xd574654e54483ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd974854e54353b18d8a])) (.tip ([0xd973954d54483b18d8a]))) (.fork (.tip
    ([0xd573954d94463b20d8a])) (.tip ([0x11974854e54353ad8d8a])))) (.fork (.fork (.tip
    ([0xd974855194393ad4d8a])) (.tip ([0x11973954d54483ad8d8a]))) (.tip
    ([0xd973954d54483b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xd973954d54483b18d8a])) (.tip
    ([0xd573654e54463b20d8a]))) (.fork (.tip ([0xd973955214353b18d8a])) (.tip
    ([0xd574854e54463ad8d8a])))) (.fork (.fork (.tip ([0xd573955214363b18d8a])) (.tip
    ([0xe574854d54463ad8d8a]))) (.tip ([0xd573954d94483b18d8a])))) (.fork (.fork (.fork (.tip
    ([0xd574854e54463ad8d8a])) (.tip ([0x12173954d54463ad8d8a]))) (.fork (.tip
    ([0xd974854d54393b18d8a])) (.tip ([0x12173554e54463ad8d8a])))) (.fork (.fork (.tip
    ([0xd974854e54463ad4d8a])) (.tip ([0xd973954d54483b18d8a]))) (.tip
    ([0xd574854e54363b18d8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd973955214353b18d8a])) (.tip ([0xd573955214463ad8d8a]))) (.fork (.tip
    ([0xd974854e54463ad4d8a])) (.tip ([0xd573955214463ad8d8a])))) (.fork (.fork (.tip
    ([0xd574854e54463ad8d8a])) (.tip ([0x11973954d54483ad8d8a]))) (.fork (.tip
    ([0xd573654e54463b20d8a])) (.tip ([0xd573654e54483b18d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd573954d94483b18d8a])) (.tip ([0xd574855194393ad8d8a]))) (.fork (.tip
    ([0x11973954d54483ad8d8a])) (.tip ([0x11973954d54483ad8d8a])))) (.fork (.fork (.tip
    ([0xd973955214463ad4d8a])) (.tip ([0xd974854d54393b18d8a]))) (.tip
    ([0x12173954d54463ad8d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0x12173554e54363b18d8a]))
    (.tip ([0xd974854d54393b18d8a]))) (.fork (.tip ([0xd974654e54483ad4d8a])) (.tip
    ([0xd573955194483ad8d8a])))) (.fork (.fork (.tip ([0xd574854d94463ae4d8a])) (.tip
    ([0xd574654e54483ad8d8a]))) (.tip ([0xd574854e54463ad8d8a])))) (.fork (.fork (.fork (.tip
    ([0xe574654d54483ad8d8a])) (.tip ([0xd973554e54463b20d8a]))) (.fork (.tip
    ([0xd574855194393ad8d8a])) (.tip ([0xd573954d94463b20d8a])))) (.fork (.fork (.tip
    ([0x11973954d54483ad8d8a])) (.tip ([0xd574654e54483ad8d8a]))) (.tip
    ([0xd973955194483ad4d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11974854e54353ad8d8a])) (.tip ([0xd974654d54483ae4d8a]))) (.fork (.tip
    ([0x11973954d54483ad8d8a])) (.tip ([0xd574854e54363b18d8a])))) (.fork (.fork (.tip
    ([0xd974854d54463ae4d8a])) (.tip ([0xe573654d54463b20d8a]))) (.fork (.tip
    ([0xd973554e54463b20d8a])) (.tip ([0xd973954d54483b18d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd973554e54483b18d8a])) (.tip ([0xd973954d54483b18d8a]))) (.fork (.tip
    ([0xd573954d94483b18d8a])) (.tip ([0xd574854e54363b18d8a])))) (.fork (.fork (.tip
    ([0xd573955214463ad8d8a])) (.tip ([0xd974854e54353b18d8a]))) (.tip ([0xd973554e54483b18d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xd574855194393ad8d8a])) (.tip ([0x12173954d54463ad8d8a])))
    (.fork (.tip ([0xd573654e54483b18d8a])) (.tip ([0xe573654d54483b18d8a])))) (.fork (.fork (.tip
    ([0x11974854e54353ad8d8a])) (.tip ([0xd973554e54483b18d8a]))) (.tip ([0xe573654d54483b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xd573955194483ad8d8a])) (.tip ([0xd573954d94483b18d8a]))) (.fork
    (.tip ([0xd574854e54363b18d8a])) (.tip ([0xd973954d54483b18d8a])))) (.fork (.fork (.tip
    ([0xd573955214363b18d8a])) (.tip ([0xd574854e54363b18d8a]))) (.tip
    ([0xd573954d94463b20d8a])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xd974855194393ad4d8a])) (.tip ([0xd974854d54393b18d8a]))) (.fork (.tip
    ([0xd573955214363b18d8a])) (.tip ([0xd574854e54363b18d8a])))) (.fork (.fork (.tip
    ([0xd574854d94393b18d8a])) (.tip ([0xd573955214363b18d8a]))) (.fork (.tip
    ([0xe574654d54483ad8d8a])) (.tip ([0xd574854e54463ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd973954d54483b18d8a])) (.tip ([0xd574854e54463ad8d8a]))) (.fork (.tip
    ([0x11974854d54393ad8d8a])) (.tip ([0xd573955214463ad8d8a])))) (.fork (.fork (.tip
    ([0xd573654e54463b20d8a])) (.tip ([0xd973554e54483b18d8a]))) (.tip ([0xd573955214463ad8d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xd974654e54483ad4d8a])) (.tip ([0xe573654d54483b18d8a])))
    (.fork (.tip ([0xd574854d94463ae4d8a])) (.tip ([0xd973554e54483b18d8a])))) (.fork (.fork (.tip
    ([0xd973554e54463b20d8a])) (.tip ([0xd974854e54353b18d8a]))) (.fork (.tip
    ([0xd973954d54483b18d8a])) (.tip ([0x11974854e54353ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd973954d54463b20d8a])) (.tip ([0xd574854d94463ae4d8a]))) (.fork (.tip
    ([0xd974854e54463ad4d8a])) (.tip ([0xd573955214463ad8d8a])))) (.fork (.fork (.tip
    ([0xd974854d54393b18d8a])) (.tip ([0xd573654e54483b18d8a]))) (.tip
    ([0x12173954d54363b18d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd573954d94483b18d8a])) (.tip ([0x11973554e54483ad8d8a]))) (.fork (.tip
    ([0x12173554e54463ad8d8a])) (.tip ([0x11973954d54483ad8d8a])))) (.fork (.fork (.tip
    ([0xe574854d54363b18d8a])) (.tip ([0xe574854d54463ad8d8a]))) (.fork (.tip
    ([0xd974854d54463ae4d8a])) (.tip ([0xd574854e54463ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0x11974854d54393ad8d8a])) (.tip ([0x11973955214353ad8d8a]))) (.fork (.tip
    ([0x12173554e54363b18d8a])) (.tip ([0x12173954d54363b18d8a])))) (.fork (.fork (.tip
    ([0xd574854d94463ae4d8a])) (.tip ([0xd573654e54463b20d8a]))) (.tip ([0xe574854d54463ad8d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xd574854e54463ad8d8a])) (.tip ([0xd974854d54393b18d8a])))
    (.fork (.tip ([0xd973955194483ad4d8a])) (.tip ([0xd973954d54483b18d8a])))) (.fork (.fork (.tip
    ([0xe574654d54483ad8d8a])) (.tip ([0xd973554e54483b18d8a]))) (.tip ([0x11974854e54353ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xe573654d54463b20d8a])) (.tip ([0xd574854e54363b18d8a]))) (.fork
    (.tip ([0x11974854d54393ad8d8a])) (.tip ([0xd573654e54483b18d8a])))) (.fork (.fork (.tip
    ([0x12173554e54463ad8d8a])) (.tip ([0x11973955214353ad8d8a]))) (.tip
    ([0x12173554e54463ad8d8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd574855194393ad8d8a])) (.tip ([0x11973954d54483ad8d8a]))) (.fork (.tip
    ([0xd974854d54393b18d8a])) (.tip ([0x11973954d54483ad8d8a])))) (.fork (.fork (.tip
    ([0x11974854e54353ad8d8a])) (.tip ([0xd573954d94483b18d8a]))) (.fork (.tip
    ([0xd573955214363b18d8a])) (.tip ([0xd573654e54483b18d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd974854d54393b18d8a])) (.tip ([0xd573654e54483b18d8a]))) (.fork (.tip
    ([0xd574854e54463ad8d8a])) (.tip ([0xd573654e54483b18d8a])))) (.fork (.fork (.tip
    ([0xd974654e54483ad4d8a])) (.tip ([0xd973954d54483b18d8a]))) (.tip ([0xd973955214353b18d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xd974855194393ad4d8a])) (.tip ([0xd573954d94483b18d8a])))
    (.fork (.tip ([0x11973554e54483ad8d8a])) (.tip ([0xe574854d54463ad8d8a])))) (.fork (.fork (.tip
    ([0xd973554e54463b20d8a])) (.tip ([0xe573654d54483b18d8a]))) (.tip ([0xd573955214363b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xd974654d54483ae4d8a])) (.tip ([0xd574854e54363b18d8a]))) (.fork
    (.tip ([0xe574654d54483ad8d8a])) (.tip ([0x12173954d54363b18d8a])))) (.fork (.fork (.tip
    ([0x11973954d54483ad8d8a])) (.tip ([0x12173954d54463ad8d8a]))) (.tip
    ([0xd574854e54463ad8d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x12173554e54463ad8d8a])) (.tip ([0xd573954d94463b20d8a]))) (.fork (.tip
    ([0xd974854e54463ad4d8a])) (.tip ([0xd973554e54483b18d8a])))) (.fork (.fork (.tip
    ([0xd973554e54483b18d8a])) (.tip ([0xd573954d94463b20d8a]))) (.fork (.tip
    ([0x12173954d54463ad8d8a])) (.tip ([0xd574854e54463ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd974854d54463ae4d8a])) (.tip ([0xd574654e54483ad8d8a]))) (.fork (.tip
    ([0xd973954d54463b20d8a])) (.tip ([0x12173954d54463ad8d8a])))) (.fork (.fork (.tip
    ([0xd573955214363b18d8a])) (.tip ([0xd573955194483ad8d8a]))) (.tip ([0xd574854e54463ad8d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xd574854d94393b18d8a])) (.tip ([0xd574854d94393b18d8a])))
    (.fork (.tip ([0xd973554e54483b18d8a])) (.tip ([0xd573955214463ad8d8a])))) (.fork (.fork (.tip
    ([0xe574854d54363b18d8a])) (.tip ([0x12173954d54463ad8d8a]))) (.tip ([0xd573954d94463b20d8a]))))
    (.fork (.fork (.fork (.tip ([0xd974654e54483ad4d8a])) (.tip ([0xd574854e54363b18d8a]))) (.fork
    (.tip ([0xd573954d94483b18d8a])) (.tip ([0xe574654d54483ad8d8a])))) (.fork (.fork (.tip
    ([0xd573954d94483b18d8a])) (.tip ([0x11973954d54483ad8d8a]))) (.tip
    ([0xd573955194483ad8d8a])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11974854e54353ad8d8a])) (.tip ([0xd973954d54483b18d8a]))) (.fork (.tip
    ([0xd573654e54483b18d8a])) (.tip ([0xe574854d54463ad8d8a])))) (.fork (.fork (.tip
    ([0xd573955214463ad8d8a])) (.tip ([0x11973554e54483ad8d8a]))) (.fork (.tip
    ([0xd974854d54393b18d8a])) (.tip ([0xd574854e54463ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd974654d54483ae4d8a])) (.tip ([0xd574854e54363b18d8a]))) (.fork (.tip
    ([0xd973955214463ad4d8a])) (.tip ([0xd574854e54463ad8d8a])))) (.fork (.fork (.tip
    ([0xd973955194483ad4d8a])) (.tip ([0xd574854e54463ad8d8a]))) (.tip ([0xd573955214463ad8d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xd973955214463ad4d8a])) (.tip ([0xd574854e54463ad8d8a])))
    (.fork (.tip ([0xd973955214463ad4d8a])) (.tip ([0x11973954d54483ad8d8a])))) (.fork (.fork (.tip
    ([0xd574654e54483ad8d8a])) (.tip ([0xe574854d54363b18d8a]))) (.fork (.tip
    ([0xd973954d54483b18d8a])) (.tip ([0xd574854e54463ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0x12173954d54363b18d8a])) (.tip ([0xd973955214353b18d8a]))) (.fork (.tip
    ([0xd573654e54483b18d8a])) (.tip ([0xe574854d54363b18d8a])))) (.fork (.fork (.tip
    ([0xe574854d54463ad8d8a])) (.tip ([0xe574854d54463ad8d8a]))) (.tip
    ([0xd574854e54363b18d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd974854d54393b18d8a])) (.tip ([0x12173554e54363b18d8a]))) (.fork (.tip
    ([0xd973954d54483b18d8a])) (.tip ([0xd573955214363b18d8a])))) (.fork (.fork (.tip
    ([0xd973954d54483b18d8a])) (.tip ([0xd574854e54463ad8d8a]))) (.fork (.tip
    ([0x12173954d54363b18d8a])) (.tip ([0xd573954d94483b18d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd574854e54463ad8d8a])) (.tip ([0xd574854e54463ad8d8a]))) (.fork (.tip
    ([0xd574854d94463ae4d8a])) (.tip ([0xd574854e54363b18d8a])))) (.fork (.fork (.tip
    ([0xd573954d94483b18d8a])) (.tip ([0xd973954d54483b18d8a]))) (.tip ([0xd973955194483ad4d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xd973954d54463b20d8a])) (.tip ([0xd574855194393ad8d8a])))
    (.fork (.tip ([0xe574654d54483ad8d8a])) (.tip ([0xd573654e54463b20d8a])))) (.fork (.fork (.tip
    ([0xd573955214363b18d8a])) (.tip ([0xd973954d54463b20d8a]))) (.tip ([0xd573955214463ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xd974854d54463ae4d8a])) (.tip ([0xd973954d54483b18d8a]))) (.fork
    (.tip ([0xd973955194483ad4d8a])) (.tip ([0xd973954d54483b18d8a])))) (.fork (.fork (.tip
    ([0x12173954d54463ad8d8a])) (.tip ([0xd574854d94393b18d8a]))) (.tip
    ([0xd574854e54463ad8d8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd574654e54483ad8d8a])) (.tip ([0xd573954d94483b18d8a]))) (.fork (.tip
    ([0xd974854e54463ad4d8a])) (.tip ([0xd573654e54483b18d8a])))) (.fork (.fork (.tip
    ([0xd573955214463ad8d8a])) (.tip ([0x11973954d54483ad8d8a]))) (.fork (.tip
    ([0xe574654d54483ad8d8a])) (.tip ([0xd573955194483ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd974654d54483ae4d8a])) (.tip ([0x11974854e54353ad8d8a]))) (.fork (.tip
    ([0xe574854d54463ad8d8a])) (.tip ([0xd573955194483ad8d8a])))) (.fork (.fork (.tip
    ([0xd973955214463ad4d8a])) (.tip ([0x12173554e54463ad8d8a]))) (.tip
    ([0xe574854d54463ad8d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xd973554e54463b20d8a])) (.tip
    ([0x12173554e54363b18d8a]))) (.fork (.tip ([0xd974854d54463ae4d8a])) (.tip
    ([0x12173954d54363b18d8a])))) (.fork (.fork (.tip ([0xd973554e54463b20d8a])) (.tip
    ([0xd574654e54483ad8d8a]))) (.tip ([0xd574854e54463ad8d8a])))) (.fork (.fork (.fork (.tip
    ([0xe573654d54483b18d8a])) (.tip ([0xd573654e54483b18d8a]))) (.fork (.tip
    ([0xd973954d54483b18d8a])) (.tip ([0xd573955214363b18d8a])))) (.fork (.fork (.tip
    ([0x11973954d54483ad8d8a])) (.tip ([0xd573654e54483b18d8a]))) (.tip
    ([0xd573955194483ad8d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd574855194393ad8d8a])) (.tip ([0xd973954d54483b18d8a]))) (.fork (.tip
    ([0xd974654d54483ae4d8a])) (.tip ([0x11973554e54483ad8d8a])))) (.fork (.fork (.tip
    ([0x11973554e54483ad8d8a])) (.tip ([0x11973954d54483ad8d8a]))) (.fork (.tip
    ([0xe574854d54463ad8d8a])) (.tip ([0xd573955214463ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd973955214353b18d8a])) (.tip ([0xd974854d54463ae4d8a]))) (.fork (.tip
    ([0xd974854e54353b18d8a])) (.tip ([0xd573954d94483b18d8a])))) (.fork (.fork (.tip
    ([0xd574854e54463ad8d8a])) (.tip ([0xd574854e54463ad8d8a]))) (.tip ([0xd974654d54483ae4d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xd973955194483ad4d8a])) (.tip ([0xd573654e54463b20d8a])))
    (.fork (.tip ([0xd974854d54463ae4d8a])) (.tip ([0xe574854d54363b18d8a])))) (.fork (.fork (.tip
    ([0x11974854e54353ad8d8a])) (.tip ([0xd973954d54463b20d8a]))) (.tip ([0xd573954d94463b20d8a]))))
    (.fork (.fork (.fork (.tip ([0x11973955214353ad8d8a])) (.tip ([0xd573654e54463b20d8a]))) (.fork
    (.tip ([0xe573654d54483b18d8a])) (.tip ([0x12173954d54363b18d8a])))) (.fork (.fork (.tip
    ([0xd974854e54353b18d8a])) (.tip ([0xd574854e54463ad8d8a]))) (.tip
    ([0xd574854d94463ae4d8a]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd974855194393ad4d8a])) (.tip ([0xd973554e54483b18d8a]))) (.fork (.tip
    ([0xd573954d94483b18d8a])) (.tip ([0x12173954d54463ad8d8a])))) (.fork (.fork (.tip
    ([0xd573654e54483b18d8a])) (.tip ([0xd574854e54463ad8d8a]))) (.fork (.tip
    ([0xe574854d54463ad8d8a])) (.tip ([0x12173554e54463ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd973554e54463b20d8a])) (.tip ([0xe574654d54483ad8d8a]))) (.fork (.tip
    ([0xd574854e54363b18d8a])) (.tip ([0xd973554e54483b18d8a])))) (.fork (.fork (.tip
    ([0x11974854e54353ad8d8a])) (.tip ([0x12173554e54463ad8d8a]))) (.tip
    ([0xd973554e54483b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xd574855194393ad8d8a])) (.tip
    ([0xd574654e54483ad8d8a]))) (.fork (.tip ([0xd574854e54363b18d8a])) (.tip
    ([0xd973954d54483b18d8a])))) (.fork (.fork (.tip ([0x11973955214353ad8d8a])) (.tip
    ([0x12173954d54463ad8d8a]))) (.fork (.tip ([0xd974854d54463ae4d8a])) (.tip
    ([0xd973954d54483b18d8a]))))) (.fork (.fork (.fork (.tip ([0xd574654d94483ae4d8a])) (.tip
    ([0xd573654e54463b20d8a]))) (.fork (.tip ([0xd973954d54463b20d8a])) (.tip
    ([0xd973954d54483b18d8a])))) (.fork (.fork (.tip ([0xd574654d94483ae4d8a])) (.tip
    ([0xd573654e54463b20d8a]))) (.tip ([0xd573654e54483b18d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xd974854e54463ad4d8a])) (.tip ([0xe574654d54483ad8d8a]))) (.fork (.tip
    ([0xd573955214363b18d8a])) (.tip ([0xd574854e54363b18d8a])))) (.fork (.fork (.tip
    ([0xd974654e54483ad4d8a])) (.tip ([0xd973554e54483b18d8a]))) (.fork (.tip
    ([0xd973955194483ad4d8a])) (.tip ([0xd574854e54463ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0x12173554e54363b18d8a])) (.tip ([0xd974854e54353b18d8a]))) (.fork (.tip
    ([0xd574854d94393b18d8a])) (.tip ([0xd973954d54483b18d8a])))) (.fork (.fork (.tip
    ([0xd574854e54363b18d8a])) (.tip ([0xe573654d54463b20d8a]))) (.tip ([0xd973954d54483b18d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xd973955214353b18d8a])) (.tip ([0x11973955214353ad8d8a])))
    (.fork (.tip ([0xe574854d54463ad8d8a])) (.tip ([0xd573654e54483b18d8a])))) (.fork (.fork (.tip
    ([0xd574654d94483ae4d8a])) (.tip ([0xd573654e54483b18d8a]))) (.tip ([0x12173954d54463ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xd973955214353b18d8a])) (.tip ([0xd574654e54483ad8d8a]))) (.fork
    (.tip ([0xd974854e54463ad4d8a])) (.tip ([0xe573654d54463b20d8a])))) (.fork (.fork (.tip
    ([0xd573955214363b18d8a])) (.tip ([0xd974854e54353b18d8a]))) (.tip
    ([0x11973554e54483ad8d8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd974854e54463ad4d8a])) (.tip ([0xd573955214363b18d8a]))) (.fork (.tip
    ([0xd973955214463ad4d8a])) (.tip ([0xd573955214463ad8d8a])))) (.fork (.fork (.tip
    ([0xd574854e54363b18d8a])) (.tip ([0x11973954d54483ad8d8a]))) (.fork (.tip
    ([0xd974854e54463ad4d8a])) (.tip ([0xd973955214353b18d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd973954d54463b20d8a])) (.tip ([0xe573654d54483b18d8a]))) (.fork (.tip
    ([0xd574654d94483ae4d8a])) (.tip ([0x11973554e54483ad8d8a])))) (.fork (.fork (.tip
    ([0xd973955214353b18d8a])) (.tip ([0xd574854d94463ae4d8a]))) (.tip ([0xd974854d54463ae4d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xd573955194483ad8d8a])) (.tip ([0x11974854e54353ad8d8a])))
    (.fork (.tip ([0x11973955214353ad8d8a])) (.tip ([0xd574654e54483ad8d8a])))) (.fork (.fork (.tip
    ([0xd974854d54463ae4d8a])) (.tip ([0xd973554e54483b18d8a]))) (.tip ([0xd974854d54393b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xd573955214363b18d8a])) (.tip ([0xe573654d54483b18d8a]))) (.fork
    (.tip ([0x11973554e54483ad8d8a])) (.tip ([0xd574854e54463ad8d8a])))) (.fork (.fork (.tip
    ([0x11974854d54393ad8d8a])) (.tip ([0xd573954d94463b20d8a]))) (.tip
    ([0xd973955214463ad4d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd974654e54483ad4d8a])) (.tip ([0xd974854d54463ae4d8a]))) (.fork (.tip
    ([0xd974854d54393b18d8a])) (.tip ([0xd573954d94483b18d8a])))) (.fork (.fork (.tip
    ([0xd573654e54483b18d8a])) (.tip ([0xd973554e54483b18d8a]))) (.fork (.tip
    ([0xd973955214353b18d8a])) (.tip ([0xd573954d94483b18d8a]))))) (.fork (.fork (.fork (.tip
    ([0x11973554e54483ad8d8a])) (.tip ([0x11973554e54483ad8d8a]))) (.fork (.tip
    ([0xd573954d94463b20d8a])) (.tip ([0xd573654e54483b18d8a])))) (.fork (.fork (.tip
    ([0xd574654e54483ad8d8a])) (.tip ([0xe574854d54463ad8d8a]))) (.tip ([0xd973954d54483b18d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xd974854e54353b18d8a])) (.tip ([0xd573954d94463b20d8a])))
    (.fork (.tip ([0xd974854e54353b18d8a])) (.tip ([0xd973954d54483b18d8a])))) (.fork (.fork (.tip
    ([0xd973554e54483b18d8a])) (.tip ([0xd574854e54463ad8d8a]))) (.tip ([0xd573654e54483b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xd574854d94393b18d8a])) (.tip ([0xd573955214463ad8d8a]))) (.fork
    (.tip ([0xd973955214353b18d8a])) (.tip ([0x12173954d54463ad8d8a])))) (.fork (.fork (.tip
    ([0xd974854d54393b18d8a])) (.tip ([0x12173954d54363b18d8a]))) (.tip
    ([0xd574854d94463ae4d8a])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x12173954d54363b18d8a])) (.tip ([0xd573954d94483b18d8a]))) (.fork (.tip
    ([0x12173554e54463ad8d8a])) (.tip ([0xd574854e54363b18d8a])))) (.fork (.fork (.tip
    ([0xd574854e54463ad8d8a])) (.tip ([0xd573955214463ad8d8a]))) (.fork (.tip
    ([0xd574654e54483ad8d8a])) (.tip ([0xd574854e54463ad8d8a]))))) (.fork (.fork (.fork (.tip
    ([0x12173554e54463ad8d8a])) (.tip ([0xd574854e54363b18d8a]))) (.fork (.tip
    ([0xd573955194483ad8d8a])) (.tip ([0xd574854e54463ad8d8a])))) (.fork (.fork (.tip
    ([0xd974854e54463ad4d8a])) (.tip ([0xd573955194483ad8d8a]))) (.tip ([0xe574854d54363b18d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xd573955194483ad8d8a])) (.tip ([0xd974654d54483ae4d8a])))
    (.fork (.tip ([0xd973954d54463b20d8a])) (.tip ([0x12173554e54463ad8d8a])))) (.fork (.fork (.tip
    ([0xd974854e54353b18d8a])) (.tip ([0xd574854d94463ae4d8a]))) (.tip ([0xd573654e54483b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xd573954d94463b20d8a])) (.tip ([0xe573654d54483b18d8a]))) (.fork
    (.tip ([0xd974854d54393b18d8a])) (.tip ([0xe574854d54463ad8d8a])))) (.fork (.fork (.tip
    ([0xd574854e54463ad8d8a])) (.tip ([0xd574654e54483ad8d8a]))) (.tip
    ([0xd573955214463ad8d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd973955214353b18d8a])) (.tip ([0xd973954d54463b20d8a]))) (.fork (.tip
    ([0xd973954d54463b20d8a])) (.tip ([0xd573654e54483b18d8a])))) (.fork (.fork (.tip
    ([0xd973554e54483b18d8a])) (.tip ([0xd573955194483ad8d8a]))) (.fork (.tip
    ([0xd574654e54483ad8d8a])) (.tip ([0x12173954d54363b18d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd974854e54353b18d8a])) (.tip ([0xd573955194483ad8d8a]))) (.fork (.tip
    ([0xd973954d54463b20d8a])) (.tip ([0xe574854d54363b18d8a])))) (.fork (.fork (.tip
    ([0xd573955194483ad8d8a])) (.tip ([0xd574854e54363b18d8a]))) (.tip ([0xd573954d94463b20d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xd974854d54463ae4d8a])) (.tip ([0xd573954d94463b20d8a])))
    (.fork (.tip ([0xd974854e54353b18d8a])) (.tip ([0xd974854d54393b18d8a])))) (.fork (.fork (.tip
    ([0x12173954d54363b18d8a])) (.tip ([0x12173554e54363b18d8a]))) (.tip
    ([0xd573954d94483b18d8a])))) (.fork (.fork (.fork (.tip ([0xd574854e54463ad8d8a])) (.tip
    ([0xd573955214463ad8d8a]))) (.fork (.tip ([0x12173954d54363b18d8a])) (.tip
    ([0xe573654d54483b18d8a])))) (.fork (.fork (.tip ([0xe574854d54463ad8d8a])) (.tip
    ([0xe573654d54463b20d8a]))) (.tip ([0xd973954d54483b18d8a]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xd974854d54393b18d8a])) (.tip ([0xd574854e54463ad8d8a]))) (.fork (.tip
    ([0xd574854d94463ae4d8a])) (.tip ([0xe574854d54463ad8d8a])))) (.fork (.fork (.tip
    ([0xd574854e54463ad8d8a])) (.tip ([0x12173554e54463ad8d8a]))) (.fork (.tip
    ([0x12173554e54463ad8d8a])) (.tip ([0xd573654e54463b20d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd573954d94483b18d8a])) (.tip ([0xd973554e54463b20d8a]))) (.fork (.tip
    ([0xd574654e54483ad8d8a])) (.tip ([0xd573955214463ad8d8a])))) (.fork (.fork (.tip
    ([0xd573954d94463b20d8a])) (.tip ([0xd573654e54483b18d8a]))) (.tip ([0xe574654d54483ad8d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xd573955194483ad8d8a])) (.tip ([0xd973954d54463b20d8a])))
    (.fork (.tip ([0xd574654e54483ad8d8a])) (.tip ([0xd573955214463ad8d8a])))) (.fork (.fork (.tip
    ([0xd974854e54353b18d8a])) (.tip ([0xd973954d54483b18d8a]))) (.tip ([0xd973954d54483b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xd973955214463ad4d8a])) (.tip ([0xd574854e54463ad8d8a]))) (.fork
    (.tip ([0xd573654e54483b18d8a])) (.tip ([0xd973954d54483b18d8a])))) (.fork (.fork (.tip
    ([0xe574854d54463ad8d8a])) (.tip ([0x12173954d54363b18d8a]))) (.tip
    ([0xd574854e54463ad8d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd974854d54393b18d8a])) (.tip ([0xd573954d94483b18d8a]))) (.fork (.tip
    ([0xd574854e54363b18d8a])) (.tip ([0xd573955214463ad8d8a])))) (.fork (.fork (.tip
    ([0x11973955214353ad8d8a])) (.tip ([0xe573654d54463b20d8a]))) (.fork (.tip
    ([0xd974854e54353b18d8a])) (.tip ([0xd574854e54363b18d8a]))))) (.fork (.fork (.fork (.tip
    ([0xd973954d54483b18d8a])) (.tip ([0xd974854e54353b18d8a]))) (.fork (.tip
    ([0xd574854e54363b18d8a])) (.tip ([0xe574854d54463ad8d8a])))) (.fork (.fork (.tip
    ([0x11973954d54483ad8d8a])) (.tip ([0xd973954d54463b20d8a]))) (.tip
    ([0xe574854d54363b18d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xd574854e54463ad8d8a])) (.tip
    ([0xd574854d94463ae4d8a]))) (.fork (.tip ([0xd574854e54363b18d8a])) (.tip
    ([0xd574854e54363b18d8a])))) (.fork (.fork (.tip ([0x11973554e54483ad8d8a])) (.tip
    ([0xd574854e54363b18d8a]))) (.tip ([0xd973554e54483b18d8a])))) (.fork (.fork (.fork (.tip
    ([0xd974854d54463ae4d8a])) (.tip ([0xd573654e54483b18d8a]))) (.fork (.tip
    ([0xd574854e54363b18d8a])) (.tip ([0x12173954d54463ad8d8a])))) (.fork (.fork (.tip
    ([0xd573654e54483b18d8a])) (.tip ([0xd574854e54463ad8d8a]))) (.tip
    ([0xd973954d54463b20d8a]))))))))))) i)

end KnightMoveScan

end Knot
